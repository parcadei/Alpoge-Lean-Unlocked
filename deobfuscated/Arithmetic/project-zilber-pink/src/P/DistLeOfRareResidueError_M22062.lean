import P.ConjugatePeriodLatticeTrans_M84948
import P.PolynomialExpressionBoundMapOfMonomial_M60160
import P.EvalAndPolyNeZeroOfValuationOne_M15888

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra MvPowerSeries IsLocalRing
open scoped Classical
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x y : T.X} {g : T.G} {p : ℕ} {f : T.R} {a b : ℂ}
  {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {σ : Type} {F : MvPowerSeries σ ℂ} {v : T.R →+ ℂ}

theorem exists_map_of_aeval_eq_zero_iff {A κ L : Type} [CommRing A] [Field κ] [Field L] (r : A →+* κ) (h : ∀ b, ∃ a a', b = r a / r a') (t : A →+* L)
    (z : ∀ a, r a = 0 ↔ t a = 0) : ∃ θ : κ →+* L, ∀ a, θ (r a) = t a := by
  let _ := r.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ κ).2 r.kerLift_injective
  have := IsFractionRing.of_field (A ⧸ RingHom.ker r) κ fun b => (h b).elim fun a ⟨a', e⟩ => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a', e⟩
  exact ⟨_, fun a => IsFractionRing.lift_algebraMap (K := κ) (RingHom.lift_injective_of_ker_le_ideal (RingHom.ker r)
    (fun a => (z a).1) fun a => (z a).2) (Ideal.Quotient.mk _ a)⟩
theorem is_alg_closed_residue_field {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun f u i => by
  obtain ⟨g, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective f) u
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K g (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨g, q, e⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at e
  exact ⟨_, (Polynomial.eval_map_apply _ y).trans ((congrArg _ e).trans (map_zero _))⟩
variable (V)
abbrev integer_index := V.comap (algebraMap Alg_100 ℂ)
abbrev triple_iterate_le_of_ack_bound := ResidueField (integer_index V)
def automorphy_factor_ne_zero_of_iso : integer_index V →+* ℂ := (algebraMap Alg_100 ℂ).comp (integer_index V).subtype
def dist_le_of_rare_residue_error (a : ℂ) : triple_iterate_le_of_ack_bound V := if h : a ∈ V ∧ a ∈ Alg_100 then residue _ ⟨⟨a, h.2⟩, h.1⟩ else 0
def hypersurface_rank_condition (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map (automorphy_factor_ne_zero_of_iso V)).range
instance : IsAlgClosed (triple_iterate_le_of_ack_bound V) := have := IsAlgClosure.isAlgClosed ℚ (K := Alg_100); is_alg_closed_residue_field _
variable {V}
theorem reduction_eq_residue (w : integer_index V) : dist_le_of_rare_residue_error V (automorphy_factor_ne_zero_of_iso V w) = residue _ w := dif_pos ⟨w.2, w.1.2⟩
theorem mem_range_iff_algebraic : a ∈ (automorphy_factor_ne_zero_of_iso V).range ↔ a ∈ V ∧ a ∈ Alg_100 := ⟨fun ⟨w, e⟩ => e ▸ ⟨w.2, w.1.2⟩, fun h => ⟨⟨⟨a, h.2⟩, h.1⟩, rfl⟩⟩
theorem submodule_bound_of_compatible_valuations (w : integer_index V) : residue _ w = 0 ↔ V.valuation (automorphy_factor_ne_zero_of_iso V w) < 1 :=
  (residue_eq_zero_iff w).trans (((integer_index V).valuation_lt_one_iff w).trans (by rw [dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3]; rfl))
theorem reduced_pullback_finite_type (h : a ∈ (automorphy_factor_ne_zero_of_iso V).range) : dist_le_of_rare_residue_error V a = 0 ↔ V.valuation a < 1 := by obtain ⟨w, rfl⟩ := h; rw [reduction_eq_residue, submodule_bound_of_compatible_valuations]
theorem residue_map_eq_of_prime (h : a ∈ (automorphy_factor_ne_zero_of_iso V).range) (k : b ∈ (automorphy_factor_ne_zero_of_iso V).range) : dist_le_of_rare_residue_error V a = dist_le_of_rare_residue_error V b ↔ V.valuation (a - b) < 1 := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨w', rfl⟩ := k
  rw [reduction_eq_residue, reduction_eq_residue, ← map_sub, ← submodule_bound_of_compatible_valuations, map_sub, sub_eq_zero]
theorem exists_algebraic_zmod_algebra [Fact p.Prime] (l : V.valuation p < 1) : ∃ _ : Algebra (ZMod p) (triple_iterate_le_of_ack_bound V), Algebra.IsAlgebraic (ZMod p) (triple_iterate_le_of_ack_bound V) := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue (integer_index V)) p).symm.trans ((submodule_bound_of_compatible_valuations _).2 (by rwa [map_natCast])))
  let _ := ZMod.algebra (triple_iterate_le_of_ack_bound V) p
  refine ⟨_, ⟨fun b => ?_⟩⟩
  obtain ⟨w, rfl⟩ := residue_surjective b
  obtain ⟨f, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 w.1.2)
  refine ⟨f.primPart.map (algebraMap ℤ _), fun o => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (f.isPrimitive_primPart _
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      ((Polynomial.coeff_map (algebraMap ℤ (ZMod p)) i).symm.trans (by rw [o]; rfl)))), ?_⟩
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := triple_iterate_le_of_ack_bound V) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_map_algebraMap]
  refine (Polynomial.aeval_algHom_apply (residue (integer_index V)).toIntAlgHom w _).trans ((submodule_bound_of_compatible_valuations _).2 ?_)
  exact (congrArg _ ((Polynomial.aeval_algHom_apply (automorphy_factor_ne_zero_of_iso V).toIntAlgHom w _).symm.trans
    (Polynomial.aeval_primPart_eq_zero z e))).trans_lt ((map_zero _).trans_lt zero_lt_one)
theorem exists_residue_hom {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ a, φ a ∈ (automorphy_factor_ne_zero_of_iso V).range) : ∃ t : R →+* triple_iterate_le_of_ack_bound V, ∀ a, t a = dist_le_of_rare_residue_error V (φ a) :=
  (factorial_mem_prime_of_log_norm_bound (automorphy_factor_ne_zero_of_iso V) (Subtype.val_injective.comp Subtype.val_injective) φ).elim fun e q => ⟨(residue _).comp (e.comp ((RingHom.id R).codRestrict _ h)),
    fun a => (reduction_eq_residue _).symm.trans (congrArg _ (q ⟨a, h a⟩))⟩
theorem integral_series_iff_coeff_mem_range : F ∈ hypersurface_rank_condition V σ ↔ ∀ μ, coeff μ F ∈ (automorphy_factor_ne_zero_of_iso V).range :=
  ⟨fun ⟨G, e⟩ μ => ⟨coeff μ G, congrArg (coeff μ) e⟩, fun h => ⟨fun μ => (h μ).choose, MvPowerSeries.ext fun μ => (h μ).choose_spec⟩⟩
theorem exists_coeffwise_polynomial_hom : ∃ t : hypersurface_rank_condition V σ →+* MvPowerSeries σ (triple_iterate_le_of_ack_bound V), ∀ F μ, coeff μ (t F) = dist_le_of_rare_residue_error V (coeff μ F.1) :=
  (factorial_mem_prime_of_log_norm_bound (map (σ := σ) (automorphy_factor_ne_zero_of_iso V)) (fun _ _ e => MvPowerSeries.ext fun μ => Subtype.ext (Subtype.ext (congrArg (coeff μ) e))) (.id _)).elim
    fun e q => ⟨(map (residue _)).comp e, fun F μ => (reduction_eq_residue _).symm.trans (congrArg (dist_le_of_rare_residue_error V <| coeff μ ·) (q F))⟩
def derivation_residue_set : hypersurface_rank_condition V σ →+* MvPowerSeries σ (triple_iterate_le_of_ack_bound V) := exists_coeffwise_polynomial_hom.choose
theorem coeff_residue_series (F : hypersurface_rank_condition V σ) (μ : σ →₀ ℕ) : coeff μ (derivation_residue_set F) = dist_le_of_rare_residue_error V (coeff μ F.1) := exists_coeffwise_polynomial_hom.choose_spec F μ
theorem valuation_extension_from_projection (F : hypersurface_rank_condition V σ) : derivation_residue_set F = 0 ↔ WeightedIrreducibilityBounds V F.1 := MvPowerSeries.ext_iff.trans (forall_congr' fun μ => by
  rw [coeff_residue_series, map_zero, reduced_pullback_finite_type (integral_series_iff_coeff_mem_range.1 F.2 μ)])
theorem mem_of_compatible_ring_lift (residue_approximation_of_discrete_norm : valued_extension_condition_9) (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V y I τ) (r : m.cartier_image_condition Alg_100 y) (h : CompatibleRingLift V (τ f)) : τ f ∈ hypersurface_rank_condition V _ :=
  integral_series_iff_coeff_mem_range.2 fun μ => mem_range_iff_algebraic.2 ⟨h μ, (residue_approximation_of_discrete_norm T m V p G y I τ c).1 r f μ⟩
theorem eval_mem_range_of_mem_valuation_subring (r : m.cartier_image_condition Alg_100 y) (h : T.ev y f ∈ V) : T.ev y f ∈ (automorphy_factor_ne_zero_of_iso V).range := mem_range_iff_algebraic.2 ⟨h, mem_algebraicClosure_iff.2 (PadicComplexRealization.is_algebraic_eval_of_cartier_image r f)⟩
theorem exists_smul_projective_repr {t : ℂˣ} (u : V.valuation t.1 = 1) (h : m.WittCoordinateLift V y) : m.WittCoordinateLift V (t • y) :=
  ⟨fun i => (show T.ev (t • y) (m.z i) = t.1 ^ 1 * T.ev y (m.z i) from m.map_zeta_ratio_inv_action i t y).symm ▸
    mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i), h.2.imp fun c q => ⟨q.1, by
    rw [show T.ev (t • y) _ = _ from m.monomial_degree_condition c t y, map_mul, map_pow, u, one_pow, one_mul, q.2]⟩⟩
theorem valuation_mul_lt_one_of_le_of_lt_1 (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 :=
  (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt h)
theorem realization_intertwines_conjugate_action {s : ℂˣ} {Φ : InvariantTensorStabilizer T} (h : Int_100 s g Φ) (a : T.G) (f : T.R) : Φ (T.ρ a f) = T.ρ (g⁻¹ * a * g) (Φ f) := eq_of_agree_on_eigenvectors fun x => by
  rw [h, eval_action, eval_action, h, T.adjoint_commutator_estimate, ← mul_smul, ← mul_smul g, show g * (g⁻¹ * a * g)⁻¹ = a⁻¹ * g by group]
theorem separates_of_inseparable_comparison {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s Φ φ} (h : InseparableResidueComparison p s g Φ r r φ) (c : valuation_relation_condition m V y I τ) (q : m.WittCoordinateLift V (s • g • y)) :
    separates_subsets Φ r r φ τ := h.reg 1 (one_mem _) 1 (one_mem _) Φ y I τ (by simpa using h.pb) c (by simpa using q)

theorem differential_elimination_bound (h : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (γ : m.Γ) : T.ρ (QuotientGroup.mk γ : m.lie_germ_condition A).out.1 f = T.ρ γ.1 f := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) γ
  rw [e, Subgroup.coe_mul, rho_mul_apply, h a.1.1 a.2]
theorem analytic_pullback_of_unit_mul [Fintype (m.lie_germ_condition A)] (h : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : ∑ q : m.lie_germ_condition A, T.ρ q.out.1 f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ ∏ q : m.lie_germ_condition A, T.ρ q.out.1 f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := by
  have k : ∀ (γ : m.Γ) (q : m.lie_germ_condition A), T.ρ γ.1 (T.ρ q.out.1 f) = T.ρ (γ • q).out.1 f := fun γ q => by
    rw [← MulAction.Quotient.mk_smul_out, differential_elimination_bound h, ← rho_mul_apply]; rfl
  exact ⟨fun γ a => (map_sum _ _ _).trans (Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩)),
    fun γ a => (map_prod _ _ _).trans (Fintype.prod_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩))⟩
theorem exists_valuation_separator_3 (G : PairedRepresentationBounds m V p) (l : Ari_100 m A) (e : m.SplitInvariantFrame V A) (h : m.WittCoordinateLift V y) (r : m.cartier_image_condition Alg_100 y) : ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧
    ∀ γ ∈ m.Γ, γ ∉ A → V.valuation (T.ev y (T.ρ γ u)) < 1 := by
  obtain ⟨_, _, _, -, g_of_lefschetz_and_symmetric_operators⟩ := G.2
  have := m.lie_germ_compatible l.1
  have := Fintype.ofFinite (m.lie_germ_condition A)
  choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun q : m.lie_germ_condition A => show ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧ (q.out.1 ∉ A → T.ev y (T.ρ q.out.1 u) = 0) from
    (em (q.out.1 ∈ A)).elim (fun a => ⟨1, one_mem _, by simp, absurd a⟩) fun a => by
      have s := h.smul (inv_mem q.out.2)
      obtain ⟨f, b⟩ := not_forall.1 fun c => a (inv_mem_iff.1 (g_of_lefschetz_and_symmetric_operators.exists_embedding_transcendental_image G.1 l.1 l.2.1 e (inv_mem q.out.2) (is_symm_congr ⟨h, s, c⟩)))
      obtain ⟨b, c⟩ := Classical.not_imp.1 b
      obtain ⟨w, d⟩ := eval_mem_range_of_mem_valuation_subring (cartier_image_smul r _) (PadicComplexRealization.eval_mem_of_generators_mem s.1 b)
      have k : ∀ x, T.ev x (f - algebraMap Alg_100 T.R w.1) = T.ev x f - T.ev (q.out.1⁻¹ • y) f := fun x => by
        rw [map_sub, AlgHom.commutes, ← d]; rfl
      exact ⟨_, sub_mem b (m.top_bound_le_subgroup_bound l.2.1 (m.derivation_variable_mem_supported w.2)), (k y).symm ▸ ((V.valuation_le_one_iff _).2
        (sub_mem (PadicComplexRealization.eval_mem_of_generators_mem h.1 b) (PadicComplexRealization.eval_mem_of_generators_mem s.1 b))).eq_of_not_lt c, fun _ => by rw [eval_action, k, sub_self]⟩
  refine ⟨∏ q, u q, prod_mem fun q _ => u1 q, by simp only [map_prod, mem_subfield_of_algebraic_sequence, Finset.prod_const_one], fun γ a b => ?_⟩
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩)) ((congrArg _ (differential_elimination_bound (m.sum_smul_div_pow_mem.1 (u1 _)).1
    ⟨γ, a⟩).symm).trans (triple_sub_one_mul_eq_zero _ fun c => b ((A.mul_mem_cancel_left (inv_mem c)).1 
      ((QuotientGroup.eq (s := A.subgroupOf m.Γ) (b := ⟨γ, a⟩)).1 (QuotientGroup.out_eq' _))))), map_zero]
  exact zero_lt_one
theorem exists_nontrivial_integral_dependence (G : PairedRepresentationBounds m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (u : ι → T.R) (h : ∀ i, u i ∈ T.exists_base_coordinates_of_galois_stable_line A)
    (l : A.relIndex m.Γ < Fintype.card ι) : ∃ c : ι → m.A V ⊤, ∑ i, (c i).1 * u i = 0 ∧ ∃ i, c i ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ := by
  obtain ⟨_, _, _, -, g_of_lefschetz_and_symmetric_operators⟩ := G.2
  have := m.lie_germ_compatible o
  have := Fintype.ofFinite (m.lie_germ_condition A)
  obtain ⟨c, e, i, z⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent T.R fun i (q : m.lie_germ_condition A) => T.ρ q.out.1 (u i) =>
    l.not_ge (q.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨B, evr_100, blm_100⟩ := m.valuation_polynomial_estimate_of_field_hypotheses c
  have := m.lie_germ_compatible evr_100.op
  have := Fintype.ofFinite (m.lie_germ_condition B)
  obtain ⟨n, q⟩ := Finset.dvd_prod_of_mem (fun q : m.lie_germ_condition B => T.ρ q.out.1 (c i)) (Finset.mem_univ (QuotientGroup.mk 1))
  have n1 := (analytic_pullback_of_unit_mul (m := m) (blm_100 i)).2
  have n0 : c i * n ≠ 0 := by
    simpa [differential_elimination_bound (blm_100 i)] using q.symm.trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero_iff _ (T.ρ _).injective).2 z)
  rw [q, differential_elimination_bound (blm_100 i), OneMemClass.coe_one, map_one, AlgEquiv.one_apply] at n1
  have power_growth_estimate_of_le_pow : n ∈ T.exists_base_coordinates_of_galois_stable_line B := fun γ a => mul_left_cancel₀ z (by rw [← n1 γ (evr_100.le a), map_mul, blm_100 i γ a])
  choose s t t1 t2 using fun j => g_of_lefschetz_and_symmetric_operators.continuous_at_gram_of_coordinates (analytic_pullback_of_unit_mul (m := m) ((ThetaLevelHypotheses B).mul_mem (blm_100 j) power_growth_estimate_of_le_pow)).1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, k⟩ := Finite.exists_max fun j => V.valuation (s j).1
  have s0 : (s j).1 ≠ 0 := fun o => by
    have := t2 i
    rw [show s i = 0 from Subtype.ext (V.valuation.zero_iff.1 (le_zero_iff.1 ((k i).trans_eq (by rw [o, map_zero])))), zero_smul,
      Finset.sum_congr rfl fun q _ => n1 _ q.out.2, Finset.sum_const, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) n0 this
  have s1 : s j ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  refine ⟨fun i => ⟨_, m.derivation_variable_mem_supported (c := s i / s j) ((V.valuation_le_one_iff _).1 ((map_div₀ V.valuation (s i).1 (s j).1).trans_le
    (div_le_one_of_le₀ (k i) zero_le')))⟩ * t i, ?_, j, fun o => t1 j (Set.mem_of_eq_of_mem (Subtype.ext (by simp [div_self s1])) o)⟩
  simp only [Subring.coe_mul, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, ← t2, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q _ => ?_, smul_zero]
  have := congrArg (T.ρ q.out.1 <| n * · (QuotientGroup.mk q.out⁻¹)) e
  simp only [Finset.sum_apply, Pi.smul_apply, differential_elimination_bound (h _), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Subgroup.coe_inv, action_inv_apply,
    Pi.zero_apply, mul_zero, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring).trans this

theorem box_divisibility_of_separation {R : Type} [CommRing R] (i : σ) (F G : MvPowerSeries σ R) : coeff (.single i 1) (F * G) =
    constantCoeff F * coeff (.single i 1) G + constantCoeff G * coeff (.single i 1) F := by
  simpa [← coeff_zero_eq_constantCoeff_apply (pderiv i _), coeff_pderiv, -Derivation.leibniz] using
    congrArg constantCoeff ((pderiv i).leibniz F G)
theorem is_term_grouped_coefficients {R : Type} [CommRing R] (i j : σ) (a : R) : coeff (.single i 1) (C a + X j) = if i = j then 1 else 0 := by
  simp [coeff_C, coeff_X, Finsupp.single_left_inj]
variable (y v) in
def BoundedMatrixComparison : Prop := (∀ f g, v (f * g) = T.ev y f * v g + T.ev y g * v f) ∧ ∀ a, v (algebraMap Alg_100 T.R a) = 0
variable (τ) in
def valuation_bound_weighted_family (ξ : Fin (T.n + 1) → ℂ) : T.R →+ ℂ := .mk' (fun f => ∑ b, ξ b * coeff (.single b 1) (τ f)) fun f g => by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
theorem weighted_valuation_eq_sum_linear_coeff (ξ : Fin (T.n + 1) → ℂ) (f : T.R) : valuation_bound_weighted_family τ ξ f = ∑ b, ξ b * coeff (.single b 1) (τ f) := rfl
theorem weighted_family_interpolates (h : relation_witness_compatible m y I τ) (ξ : Fin (T.n + 1) → ℂ) : BoundedMatrixComparison y (valuation_bound_weighted_family τ ξ) ∧ ∀ b, valuation_bound_weighted_family τ ξ (m.z (I b)) = ξ b := by
  refine ⟨⟨fun f g => ?_, fun a => (weighted_valuation_eq_sum_linear_coeff ξ _).trans (Finset.sum_eq_zero fun b _ => by
    rw [AlgHom.commutes, algebraic_number_map_eq_constant, coeff_C, if_neg (by simp), mul_zero])⟩, fun b => ?_⟩
  · simp only [weighted_valuation_eq_sum_linear_coeff, map_mul, box_divisibility_of_separation, h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [weighted_valuation_eq_sum_linear_coeff, h.2, is_term_grouped_coefficients]
    simp
theorem BoundedMatrixComparison.comp (h : BoundedMatrixComparison y v) (Φ : InvariantTensorStabilizer T) (e : ∀ f, T.ev y (Φ f) = T.ev x f) : BoundedMatrixComparison x (v.comp Φ) :=
  ⟨fun f g => (congrArg v (map_mul Φ f g)).trans (by rw [h.1, e, e]; rfl), fun a => (congrArg v (Φ.commutes a)).trans (h.2 a)⟩
theorem aev_100 (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V y I τ) (h : BoundedMatrixComparison y v) (f : T.R) : v f = ∑ b, v (m.z (I b)) * coeff (.single b 1) (τ f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  obtain ⟨k, k'⟩ := weighted_family_interpolates c.2.2 fun b => v (m.z (I b))
  let _ := Module.compHom ℂ (T.ev y : T.R →+* ℂ)
  obtain ⟨N, q⟩ := (relation_term_value T m V p G d e I ℂ).1 (v - valuation_bound_weighted_family τ fun b => v (m.z (I b))) (fun f g => by
    simp only [AddMonoidHom.sub_apply]
    change _ = T.ev y f * _ + T.ev y g * _
    rw [h.1, k.1]; ring) (fun a => sub_eq_zero.2 ((h.2 a).trans (k.2 a).symm)) (fun b => sub_eq_zero.2 (k' b).symm) f
  exact (sub_eq_zero.1 ((mul_eq_zero.1 (show T.ev y (transfer_derivation_bounds m d I ^ N) * (v f - valuation_bound_weighted_family τ _ f) = 0 from q)).resolve_left
    ((map_pow _ _ _).trans_ne (pow_ne_zero N (eva_108 u).1)))).trans (weighted_valuation_eq_sum_linear_coeff _ f)
theorem valuation_preserves_integrality_and_smallness (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V y I τ) (h : BoundedMatrixComparison y v) (i : CompatibleRingLift V (τ f)) : ((∀ b, v (m.z (I b)) ∈ V) → v f ∈ V) ∧
    ((∀ b, V.valuation (v (m.z (I b))) < 1) → V.valuation (v f) < 1) := by
  rw [aev_100 G c h f]
  exact ⟨fun q => sum_mem fun b _ => mul_mem (q b) (i _), fun q => V.valuation.map_sum_lt one_ne_zero fun b _ => valuation_mul_lt_one_of_le_of_lt_1 (q b) (i _)⟩

end finite_scale_index.valued_number_field_extension_property
