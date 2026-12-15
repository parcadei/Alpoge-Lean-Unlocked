import P.DifferentialHeightData_M88368
import P.CoeffSingleOneMul_M85686
set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.block_matrix_data
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem map_algebraic_constant_1 {σ : Type} (τ : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ) (a : Alg_100) : τ (algebraMap Alg_100 T.R a) = C a.1 :=
  (τ.commutes a).trans ((IsScalarTower.algebraMap_apply Alg_100 ℂ _ a).trans (MvPowerSeries.algebraMap_apply (R := ℂ) (A := ℂ)))
theorem coeff_single_one_const {σ : Type} (b : σ) (a : ℂ) : coeff (.single b 1) (C a) = 0 := by classical simp [coeff_C]
theorem coeff_single_var {σ : Type} [DecidableEq σ] (b c : σ) : coeff (.single b 1) (MvPowerSeries.X c : MvPowerSeries σ ℂ) =
    if b = c then 1 else 0 := by simp [coeff_X, Finsupp.single_left_inj]
theorem linear_coeff_coordinate (c : valuation_relation_condition m V x I τ) (b b') : coeff (.single b 1) (τ (m.z (I b'))) = if b = b' then 1 else 0 := by
  rw [c.2.2.2, map_add, coeff_single_one_const, coeff_single_var, zero_add]
theorem exists_nonvanishing_derivation_evaluation (h : valuation_relation_condition m V x I τ) : ∃ c ∈ m.χ, T.ev x (transfer_derivation_bounds m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (u0 : threshold_subspace_1) (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (δ : T.R →+ ℂ) (h1 : ∀ f g, δ (f * g) = T.ev x f * δ g + T.ev x g * δ f)
    (h2 : ∀ a, δ (algebraMap Alg_100 T.R a) = 0) (f : T.R) : δ f = ∑ b, coeff (.single b 1) (τ f) * δ (m.z (I b)) := by
  obtain ⟨k, hk, n⟩ := exists_nonvanishing_derivation_evaluation c
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev x).toRingHom
  obtain ⟨δ', e⟩ : ∃ δ' : T.R →+ ℂ, ∀ f, δ' f = δ f - ∑ b, coeff (.single b 1) (τ f) * δ (m.z (I b)) :=
    ⟨.mk' (fun f => δ f - ∑ b, coeff (.single b 1) (τ f) * δ (m.z (I b))) fun f g => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring, fun _ => rfl⟩
  obtain ⟨N, hN⟩ := (u0 T m V p G k hk I ℂ).1 δ' (fun f g => show _ = T.ev x f * δ' g + T.ev x g * δ' f by
    simp only [e, h1, map_mul, coeff_single_one_mul_2, c.2.2.1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (fun a => by simp only [e, h2, map_algebraic_constant_1, coeff_single_one_const, zero_mul, Finset.sum_const_zero, sub_zero]) (fun b => by simp [e, linear_coeff_coordinate c]) f
  exact sub_eq_zero.1 ((e f).symm.trans ((mul_eq_zero.1 (show T.ev x (transfer_derivation_bounds m k I ^ N) * δ' f = 0 from hN)).resolve_left (by
    rw [map_pow]; exact pow_ne_zero N n)))
theorem recursive_weight_bound (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (T : CompatibleLevelOperators) : ∃ γ : T.R →ₐ[Alg_100] Polynomial T.R, (∀ f x, (γ f).eval₂ (T.ev x : T.R →+* ℂ) 1 = T.ev x f) ∧
    ∀ j f, T.ideal_tuple_condition j f → γ f = Polynomial.monomial j f := by
  obtain ⟨h, ⟨γ, g⟩, -⟩ := parabolic_conjugation_integrality T
  refine ⟨γ, fun f x => (g f x 1).trans (by rw [one_smul]), fun j f d => Polynomial.ext fun n => sub_eq_zero.1 (h _ fun x => ?_)⟩
  have := Polynomial.eq_of_infinite_eval_eq ((γ f).map (T.ev x : T.R →+* ℂ)) ((Polynomial.monomial j f).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s hs => by
      show _ = _
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_monomial, mul_comm]
      exact (g f x (Units.mk0 s hs)).trans (d _ x))
  rw [map_sub, sub_eq_zero]
  exact (Polynomial.coeff_map _ n).symm.trans ((congrArg (·.coeff n) this).trans (Polynomial.coeff_map _ n))
theorem ideal_tuple_map {s : ℂˣ} {g : T.G} {Φ : InvariantTensorStabilizer T} (h : Int_100 s g Φ) {j : ℕ} {f : T.R} (d : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (Φ f) := fun t y => by
  show T.ev (t • y) (Φ f) = t.1 ^ j * T.ev y (Φ f)
  rw [h, h, T.adjoint_commutator_estimate, smul_comm]
  exact d t _
theorem fixed_of_conjugate_fixed (parabolic_conjugation_integrality : exists_adjoint_weight_projector) {s : ℂˣ} {g a : T.G} {Φ : InvariantTensorStabilizer T} (h : Int_100 s g Φ) {f : T.R} (e : T.ρ (g * a * g⁻¹) f = f) :
    T.ρ a (Φ f) = Φ f := sub_eq_zero.1 ((parabolic_conjugation_integrality T).1 _ fun y => by
  rw [map_sub, sub_eq_zero, ← smul_inv_smul a y, T.eval_smul_transform, h, h, ← T.eval_smul_transform (g * a * g⁻¹), e, T.adjoint_commutator_estimate, mul_smul, mul_smul, inv_smul_smul])
theorem isolate_weight_component (u0 : threshold_subspace_1) (parabolic_conjugation_integrality : exists_adjoint_weight_projector) : prime_ideal_condition_9 := fun T m V p G x I τ v c x1 tg => by
  obtain ⟨γ, g1, g2⟩ := recursive_weight_bound parabolic_conjugation_integrality T
  have map_partial_sum : ∀ f, T.ideal_tuple_condition 1 f → T.ev x f = ∑ b, coeff (.single b 1) (τ f) * T.ev x (m.z (I b)) := fun f d => by
    obtain ⟨E, e⟩ : ∃ E : T.R →+ ℂ, ∀ f, E f = (γ f).derivative.eval₂ (T.ev x : T.R →+* ℂ) 1 :=
      ⟨.mk' (fun f => (γ f).derivative.eval₂ (T.ev x : T.R →+* ℂ) 1) fun f g => by
        simp only [map_add, Polynomial.eval₂_add], fun _ => rfl⟩
    have e1 : ∀ f, T.ideal_tuple_condition 1 f → E f = T.ev x f := fun f d => by simp [e, g2 1 f d, Polynomial.derivative_monomial]
    simpa only [e1 f d, e1 _ (m.map_zeta_ratio_inv_action _)] using deriv_eval_eq_sum_linear_coeff_mul_deriv u0 G c E (fun f g => by
      simp only [e, map_mul, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul, g1]; ring)
      (fun a => by simp [e]) f
  have w : ∀ i f, T.ideal_tuple_condition 1 f → ∑ b : Fin T.n, coeff (.single b.succ 1) (τ f) * (v i (m.z (I b.succ)) -
      T.ev x (m.z (I b.succ)) * v i (m.z (I 0))) = v i f - T.ev x f * v i (m.z (I 0)) := fun i f d => by
    have : v i f = ∑ b, coeff (.single b 1) (τ f) * v i (m.z (I b)) := deriv_eval_eq_sum_linear_coeff_mul_deriv u0 G c (v i).toAddMonoidHom (tg.1 i) (fun a => by
      have := tg.1 i 1 1
      rw [mul_one, map_one (T.ev x), one_mul, left_eq_add] at this
      show v i _ = 0
      rw [Algebra.algebraMap_eq_smul_one, map_smul, this, smul_zero]) f
    rw [this, map_partial_sum f d, Fin.sum_univ_succ, Fin.sum_univ_succ, x1]
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  refine ⟨of fun b i => v i (m.z (I b.succ)) - T.ev x (m.z (I b.succ)) * v i (m.z (I 0)), fun z => ?_,
    fun s g F l pb fx h => Matrix.ext fun b i => ?_⟩
  · obtain ⟨u, u0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine u0 (tg.2 (-∑ i, u i * v i (m.z (I 0))) u fun j => ?_)
    have := congrArg ((fun b : Fin T.n => coeff (.single b.succ 1) (τ (m.z j))) ⬝ᵥ ·) e
    simp only [dotProduct_mulVec, dotProduct_zero] at this
    simp only [vecMul, dotProduct, of_apply, w _ _ (m.map_zeta_ratio_inv_action j)] at this
    rw [← this, neg_mul, neg_add_eq_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [mul_diagonal, Matrix.mul_apply]
    simp only [mollify_support_and_fderiv, of_apply, sub_mul (coeff _ _), Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      w _ _ (ideal_tuple_map pb (m.map_zeta_ratio_inv_action _)), h, pb x, fx, x1]
    ring

theorem exists_subst_hom_preserving_constant {σ σ' : Type} [Finite σ] {S : Subring ℂ} {a : σ → MvPowerSeries σ' ℂ} (z : ∀ i, constantCoeff (a i) = 0)
    (h : ∀ i, a i ∈ coordinate_sublattice_2 S σ') : ∃ l : MvPowerSeries σ ℂ →ₐ[Alg_100] MvPowerSeries σ' ℂ, (∀ F, l F = subst a F) ∧
      (∀ F, constantCoeff (l F) = constantCoeff F) ∧ (∀ F ∈ coordinate_sublattice_2 S σ, l F ∈ coordinate_sublattice_2 S σ') ∧ ∀ c i, l (C c + .X i) = C c + a i := by
  have e := substAlgHom_apply (R := ℂ) (hasSubst_of_constantCoeff_zero z)
  exact ⟨(substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars Alg_100, e, fun F => (congrArg _ (e F)).trans (constant_coeff_subst z F),
    fun F f => Set.mem_of_eq_of_mem (e F) (subst_mem_coordinate_sublattice z h f), fun c i => (map_add _ _ _).trans
      (congrArg₂ _ ((e _).trans (subst_C c)) (substAlgHom_X (hasSubst_of_constantCoeff_zero z) i))⟩
theorem is_algebraic_of_mul_le_span_pow (integral_field_realization_norm_of_coords : weighted_residue_transform) (G : PairedRepresentationBounds m V p) (b : T.R →ₐ[Alg_100] ℂ) (h : ∀ i, b (m.z i) ∈ Alg_100) (f : T.R) : b f ∈ Alg_100 := by
  obtain ⟨j, hj⟩ := ((integral_field_realization_norm_of_coords T m V p G).2.1 f).1
  have le : m.A V ⊤ ≤ Alg_100.toSubfield.toSubring.comap b.toRingHom := Subring.closure_le.2 (by
    rintro _ (⟨a, -, rfl⟩ | ⟨i, rfl⟩)
    exacts [show b (algebraMap Alg_100 T.R a) ∈ Alg_100 by rw [b.commutes]; exact a.2, h i])
  have : b (p ^ j * f) ∈ Alg_100 := mem_algebraicClosure_iff'.2 (isIntegral_trans (A := Alg_100) _
    (hj.map_of_comp_eq (b.toRingHom.restrict (m.A V ⊤) Alg_100 le) b.toRingHom rfl))
  rw [map_mul, map_pow, map_natCast] at this
  rw [← mul_div_cancel_left₀ (b f) (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero : (p : ℂ) ≠ 0))]
  exact div_mem this (pow_mem (natCast_mem _ p) j)
theorem mem_subgroup_space_of_mem_top {A : Subgroup T.G} (le : A ≤ m.Γ) {f : T.R} (h : f ∈ m.A V ⊤) : f ∈ m.B V A := Subring.subset_closure
  ⟨fun g a => (m.full f).2 ((Subring.closure_le (t := (Algebra.adjoin Alg_100 (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨a, -, rfl⟩ | h)
    exacts [Subalgebra.algebraMap_mem _ a, Algebra.subset_adjoin h]) h) g (le a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem valuation_prime_and_root_lt_one (G : PairedRepresentationBounds m V p) {π : ℂ} (h : π ^ (p - 1) = -p) : V.valuation p < 1 ∧ π ≠ 0 ∧ V.valuation π < 1 := by
  obtain ⟨hp, K, a, b, -, g⟩ := G
  have n : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  exact ⟨g.derivation_of_leibniz_1.1, fun z => neg_ne_zero.2 (Nat.cast_ne_zero.2 hp.ne_zero) (by rw [← h, z, zero_pow n]),
    (pow_lt_one_iff n).1 (by rw [← map_pow, h, Valuation.map_neg]; exact g.derivation_of_leibniz_1.1)⟩
theorem smul_mem_subring_matrix {a : ℂ} (h : V.valuation a < 1) : a ∈ V := (V.valuation_le_one_iff a).1 h.le
theorem weighted_bounds_mul {a b : ℂ} (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff b).2 k)

end finite_scale_index.ValuationLinearAlgebra.block_matrix_data
