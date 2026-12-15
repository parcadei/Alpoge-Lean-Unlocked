import P.AevalPreservesCongruence_M20497

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open MvPowerSeries IsLocalRing finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : InvariantTensorStabilizer T} {x y : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem compatible_lift_of_mul {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : CompatibleRingLift V E) (u : V.valuation (constantCoeff E) = 1) (k : CompatibleRingLift V (E * F)) :
    CompatibleRingLift V F := smo_100 (mem_of_valuation_one_of_mul_mem u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact compatible_ring_lift_subst (compatible_ring_lift_mul a h) k, u⟩
theorem subst_mem_bounded_power_series {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ bounded_power_series_subring V σ') {F : MvPowerSeries σ ℂ}
    (k : CompatibleRingLift V F) : subst a F ∈ bounded_power_series_subring V σ' := ⟨(subst_preserves_irreducibility_bounds s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact homogeneous_system_change_of_basis (k n) ((prod_mem (S := bounded_power_series_subring V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem exists_specialization_algebra {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => period_map_eq_of_normalized _⟩
theorem exists_fraction_field_factorization {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem mem_top_of_mem_bot (G : PairedRepresentationBounds m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.exi_104 a (bracket_mem_bot_right.1 h)
theorem integral_of_orbit_mem (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  exact dist_le_of_observable_family_close.T.is_integral_of_monic_eval_eq_zero _ a (fun n => G.pow_mul_mem_of_span_mul_le u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem out_not_mem_of_ne_one {q : CartierOperator m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure FilteredValuationUnit : Prop where
  integral_and_residue_independent : m.ValuationIntegralityCriterion V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.ideal_tuple_condition k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem padic_operator_condition.coefficient_property_of_finite_expansion (d : padic_operator_condition m V w A) (u : m.ValuationIntegralityCriterion V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, FilteredValuationUnit m V e w A := by
  classical
  have := finite_cartier_operator (m := m) le_rfl o
  have := Fintype.ofFinite (CartierOperator m.Γ A)
  choose k θ a b c l using fun q : CartierOperator m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.ideal_tuple_condition k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using algebra_map_mem_level_zero 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => valuation_eval_var_lt_one (map_mem_valuation_subring_of_integrality u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, ideal_tuple_condition_sum_prod _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : CartierOperator m.Γ A)), map_mul, map_mul]
  refine small (rho_quotient_out_apply (m.sum_smul_div_pow_mem.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (map_mem_valuation_subring_of_integrality u (convergent_power_series r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace FilteredValuationUnit
variable (S : FilteredValuationUnit m V e w A) (G : PairedRepresentationBounds m V p)
include S G
theorem exists_uniform_valuation_bound_of_is_algebraic (integral_field_realization_norm_of_coords : weighted_residue_transform) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((integral_field_realization_norm_of_coords T m V p G).2.1 e).2.2 (m.sum_smul_div_pow_mem.1 S.mem).2
  obtain ⟨n, r⟩ := ((integral_field_realization_norm_of_coords T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.exists_base_coordinates_of_galois_stable_line A := (ThetaLevelHypotheses A).mul_mem ((ThetaLevelHypotheses A).pow_mem (m.sum_smul_div_pow_mem.1 S.mem).1 _) a
  refine ⟨N * n, m.sum_smul_div_pow_mem.2 ⟨b, integral_of_orbit_mem G S.integral_and_residue_independent fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (mem_of_valuation_eq_one S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine mem_pullback_iff.1 ?_
  convert mul_mem (pow_mem (exists_monic_division_degree_bound ((map_pow (bilinear_operation_bound (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (integrality_of_group_action S.integral_and_residue_independent l) (valuation_transform_lt_one_iff.2 (S.off γ l c))))) n) ((integrality_of_group_action S.integral_and_residue_independent l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem field_range_le_of_ratios_generate (k : m.WittCoordinateLift V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← valuation_mul_of_left_eq_one u, ← map_mul]
  refine aeval_zero_of_universal_vanishing G S.integral_and_residue_independent (mul_mem (constantZero_1 S.mem) (convergent_power_series l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← rho_mul_apply]
  by_cases c : a ∈ A
  exacts [homogeneous_system_change_of_basis (map_mem_valuation_subring_of_integrality S.integral_and_residue_independent (convergent_power_series b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (map_mem_valuation_subring_of_integrality S.integral_and_residue_independent (convergent_power_series (mul_mem b l) S.mem))]
theorem compatible_lift_of_unit_eval (integral_field_realization_norm_of_coords : weighted_residue_transform) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (c : valuation_relation_condition m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (h : T.ι f ∈ w) :
    CompatibleRingLift V (τ f) ∧ (w.valuation (T.ι f) < 1 → WeightedIrreducibilityBounds V (τ f)) := by
  classical
  have := finite_cartier_operator (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (CartierOperator m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → CompatibleRingLift V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine smo_100 (t _ ▸ mem_of_valuation_eq_one v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : CartierOperator m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← one_out_action_eq_self (H := m.Γ) (m.sum_smul_div_pow_mem.1 b).1, one_out_action_eq_self (H := m.Γ) (m.sum_smul_div_pow_mem.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* ZeroFreePolydisc T ℂ) Finset.univ
        (fun q : CartierOperator m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : CartierOperator m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : CartierOperator m.Γ A)), one_out_action_eq_self (m.sum_smul_div_pow_mem.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine compatible_lift_iff_mem_range.2 (sum_mem fun n _ => mul_mem (compatible_lift_iff_mem_range.1 ((weighted_polynomial_degree T m V p G y).2 I τ c ⟨_, mem_top_of_mem_bot G ?_ (map_weighted_sum_of_fixed (m.sum_smul_div_pow_mem.1 b).1 n)⟩).1)
        (pow_mem (compatible_lift_iff_mem_range.1 k) n))
      rw [show (∏ q : CartierOperator m.Γ A, _) = (∏ q : CartierOperator m.Γ A, (Polynomial.X + Polynomial.C (⟨_, convergent_power_series q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => mab_100 v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.field_range_le_of_ratios_generate G c.1 u q.out.2 (out_not_mem_of_ne_one (Finset.ne_of_mem_erase n))) (PadicComplexRealization.eval_mem_of_generators_mem c.1.1 (convergent_power_series q.out.2 a))
  have h0 : CompatibleRingLift V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, CompatibleRingLift V (τ (e ^ N * f)) → CompatibleRingLift V (τ f) := fun N f k => compatible_lift_of_mul (E := τ e ^ N) (compatible_lift_iff_mem_range.2 (pow_mem (compatible_lift_iff_mem_range.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ι f ∈ w → CompatibleRingLift V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.exists_uniform_valuation_bound_of_is_algebraic G integral_field_realization_norm_of_coords a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := compatible_ring_lift_subst (h1 _ (add_mem k (one_mem _)) (mab_100 (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact valuation_eval_var_lt_one (PadicComplexRealization.eval_mem_of_generators_mem c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, evr_100, blm_100, def_100⟩ := exists_scalar_inverse_factorization G S.integral_and_residue_independent l
  rw [def_100, map_mul, AlgHom.commutes]
  exact weighted_bounds_mul (weighted_bound_const evr_100) (h3 _ ((ThetaLevelHypotheses A).mul_mem ((ThetaLevelHypotheses A).algebraMap_mem _) a) blm_100)
theorem trdeg_of_independent_coordinate_polynomials (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := finite_cartier_operator (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (CartierOperator m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, mem_top_of_mem_bot G (sum_mem fun q _ => convergent_power_series q.out.2 b) (fixes_residue_of_fixes_generators (m.sum_smul_div_pow_mem.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : CartierOperator m.Γ A)), one_out_action_eq_self (m.sum_smul_div_pow_mem.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (out_not_mem_of_ne_one (Finset.ne_of_mem_erase n))) (map_mem_valuation_subring_of_integrality S.integral_and_residue_independent (convergent_power_series q.out.2 a))
theorem homogeneous_descent_of_ratio_generation (galois_valuation_estimate : matrix_descent_1) (c : valuation_relation_condition m V x I τ) (a : f ∈ m.B V A) (d : T.ideal_tuple_condition j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.ideal_tuple_condition k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, h_loc_7310⟩ := exists_specialization_algebra (T.ι.comp (m.B V A).subtype) w fun a => map_mem_valuation_subring_of_integrality S.integral_and_residue_independent a.2
  have family_projection_1 : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, h_loc_7310, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := exists_fraction_field_factorization (ρ.comp (Subring.inclusion (m.top_bound_le_subgroup_bound S.lv.2)))
  have spe_100 : ∀ a, i (r a) = ρ ⟨a.1, m.top_bound_le_subgroup_bound S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : ReductionCompatible r := ⟨fun a => by rw [← map_eq_zero i, spe_100, h_loc_7310]; exact (S.integral_and_residue_independent a).2, e2⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := S.trdeg_of_independent_coordinate_polynomials G a
  obtain ⟨v, v1, v2⟩ := S.trdeg_of_independent_coordinate_polynomials G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, spe_100, spe_100, (family_projection_1 ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (family_projection_1 ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 mem_subfield_of_algebraic_sequence, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((h_loc_7310 ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := c.2.1
  obtain ⟨N, h, k⟩ := galois_valuation_estimate T m m V p _ _ r r G G R R l l1 I ⟨_, transfer_derivation_mem G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := (m.sum_smul_div_pow_mem.1 a).2
    refine dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 (R := m.A V ⊤) ⟨P, scaled_corrections_mem_valuation_subring, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, h_loc_7310, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) BinaryPolynomial_1).trans_lt (by simp)
  have b := pow_mem (transfer_derivation_mem G l I) (N + 1)
  obtain ⟨n, t⟩ := exists_coeff_valuation_one (T.ev x : T.R →+* ℂ) (fun n => m.eval_mem_of_generators_mem_1 c.1.1 _ (m.weight_coefficient_mem_algebra b n)) (by simp [exists_square_decomposition_of_quartic])
  refine ⟨_, _, m.weight_coefficient_mem_algebra h.2 (n + j), _, m.weight_coefficient_mem_algebra b n, recursive_coeff_mem_1 _ _, t, ?_⟩
  have := grw S.integral_and_residue_independent (sub_mem (mul_mem (m.top_bound_le_subgroup_bound S.lv.2 b) a) (m.top_bound_le_subgroup_bound S.lv.2 h.2)) (by
    rw [map_sub]
    exact (family_projection_1 (⟨_, m.top_bound_le_subgroup_bound S.lv.2 (transfer_derivation_mem G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.top_bound_le_subgroup_bound S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← spe_100 h, ← k, map_mul, map_pow, spe_100])) (n + j)
  rwa [co, map_sub T.recursive_weight_bound, Polynomial.coeff_sub, show (T.recursive_weight_bound _).coeff _ = _ from coefficient_mul_convolution d _ n] at this
end FilteredValuationUnit
theorem exists_transform_lift_2 (h : m.WittCoordinateLift V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (PadicComplexRealization.witt_coordinate_lift_iff.1 h).2; (PadicComplexRealization.ultrametric_theta_torsion_criterion k).imp e
theorem valuation_one_of_comparison {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (valuation_eq_one_of_mul_eq_one u (pow_mem v p) (mab_100 (by simp [u', v']) h)).imp_right fun z => bounded_doubled_coordinates v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem height_data_reindex (G : PairedRepresentationBounds m V p) (b : Int_100 s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.WittCoordinateLift V y ∧ m.WittCoordinateLift V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (symplectic_similitude_restriction p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) :
    ∃ w, DualLieFrames m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using homogeneous_system_change_of_basis (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.eval_mem_of_generators_mem_1 (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.map_aeval_eq_zero_of_ker_le V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.linear_dependence_of_minpoly_degree_bound.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, evr_100, blm_100⟩ => ⟨a * b, K.linear_dependence_of_minpoly_degree_bound.mul_notMem a1 evr_100, fun y k u => by
        have := valuation_eq_one_of_mul_eq_one (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, blm_100 y k this.2]⟩ }
  obtain ⟨q, _, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => valuation_eval_var_lt_one (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := dist_le_of_observable_family_close.T.exists_alg_closed_valuation_extension (f := T.ι.comp C.subtype) (local_inclusion_injective.comp Subtype.val_injective) q
  have u : m.ValuationIntegralityCriterion V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 definable_formula_exists_arrays z ⟨a, n, fun _ _ => id⟩, fun z => bracket_quadratic_form_le fun y l => PadicComplexRealization.eval_specialization_eq_eval_1 (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := exists_coordinate_valuation_one G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, bounded_doubled_coordinates (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 definable_formula_exists_arrays ((k ⟨_, φ i⟩).2.1 n)
    ⟨projective_filtration_family m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => mem_image_iff_mul_vec_mem ((h y t).2.2 i l)⟩).2.2
      (bracket_quadratic_form_le fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => PadicComplexRealization.eval_mem_of_generators_mem (h y l).1.1 a⟩).2.2
        (bracket_quadratic_form_le fun y l => valuation_eval_var_lt_one (PadicComplexRealization.eval_mem_of_generators_mem (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := exists_transform_lift_2 (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (valuation_one_of_comparison G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem integrality_criterion_action (G : PairedRepresentationBounds m V p) (i : m.OrderedFamilyIso V m g) (u : m.ValuationIntegralityCriterion V w) : m.ValuationIntegralityCriterion V (bilinear_operation_bound (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ bilinear_operation_bound (T.ρ g) w := fun a => mem_pullback_iff.2 (map_mem_valuation_subring_of_integrality u ((i.1 _).2 (m.top_bound_le_subgroup_bound bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_scalar_inverse_factorization G u (valuation_transform_lt_one_iff.1 l)
    obtain ⟨e, e1, e2, spe_100⟩ := transcendence_basis_derivation_estimate G bot_le u mem_fixed_space_bot_1 c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using curve_point_vanishing_of_fiber_hypotheses))]; exact zero_mem _)
    have := map_mem_valuation_subring_of_integrality u ((i.1 _).2 (bracket_mem_bot_right.2 (K.integral_field_realization_norm_of_coords (f := T.ρ g⁻¹ (algebraMap Alg_100 T.R c⁻¹ * e)) fun v t => mem_of_valuation_one_of_mul_mem (t.exists_adjoin_coeffs_of_valuation_cover n)
      (map_mul T.ι _ _ ▸ map_mem_valuation_subring_of_integrality t ((i.1 _).1 (by rw [map_mul, action_inv_apply]; convert spe_100 using 1; ring))))))
    have := small ((u.valuation_map_lt_one_iff_2 c).2 c1) this
    rw [action_inv_apply, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := dist_le_of_observable_family_close.T.exists_balanced_affine_rescaling (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (valuation_transform_lt_one_iff.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.valuation_map_lt_one_iff_2 c).2 l))
theorem eventually_exists_fixed_witness (a : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.eval_smul_transform γ f x)
theorem action_preserves_valuation_ideal (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (l : γ ∈ m.Γ) : valuation_relation_condition m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (eventually_exists_fixed_witness (m.mem_of_mem_function_space (transfer_derivation_mem G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using eval_action γ⁻¹ x f), fun b =>
      (congrArg τ (m.mem_subgroup_space_of_mem_top _ _ (inv_mem l))).trans ((eventually_exists_fixed_witness (m.mem_subgroup_space_of_mem_top (I b)) l x).symm ▸ c.2.2.2 b)⟩

end finite_scale_index.analytic_index_list_1
