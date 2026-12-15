import P.ExistsUniformValuationBoundOfIsAlgebra_M08597

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open MvPowerSeries IsLocalRing finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open matrix_coordinate_polynomial (IsRationalIsomorphismWithDenominators NondegenerateThetaFrame)
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G}
  {g β γ η η' : T.G} {s t : ℂˣ} {Φ Φ' : InvariantTensorStabilizer T} {x y : T.X} {I I' : FiniteRelationWitnesses m} {τ τ' : determinant_product_equations T}

theorem nsmul_eq_zero_iff_mem_lattice {σ : Type} {F : MvPowerSeries σ ℂ} (h : V.valuation (constantCoeff F) = 1) : ¬ WeightedIrreducibilityBounds V F := fun k => (k 0).ne h
theorem valuation_eq_one_of_constant_coeff (W : DifferentialHeightData m V τ w) (h : CompatibleRingLift V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  bounded_doubled_coordinates (W.2 f h).1 fun k => nsmul_eq_zero_iff_mem_lattice u ((W.2 f h).2.1 k)
theorem compatible_lift_of_generators (Ψ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ) (h : ∀ i, CompatibleRingLift V (Ψ (m.z i))) (a : f ∈ m.A V ⊤) : CompatibleRingLift V (Ψ f) := compatible_lift_iff_mem_range.2 (m.generated_subring_le
  (S := (complex_power_series_subring V _).comap (Ψ : T.R →+* ZeroFreePolydisc T ℂ)) (fun c k => show Ψ _ ∈ complex_power_series_subring V _ by rw [AlgHom.commutes]; exact compatible_lift_iff_mem_range.1 (compatible_ring_lift_const k))
    (fun i => compatible_lift_iff_mem_range.1 (h i)) a)
theorem valuation_div_lt_one_iff (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) : ∃ w, DifferentialHeightData m V τ w ∧ ∀ f f' u, CompatibleRingLift V (u * τ f) → CompatibleRingLift V (u * τ f') →
    ¬ WeightedIrreducibilityBounds V (u * τ f') → (w.valuation (T.ι f / T.ι f') < 1 ↔ WeightedIrreducibilityBounds V (u * τ f)) := by
  replace weighted_polynomial_degree := (weighted_polynomial_degree T m V p G x).2 I τ c
  have ⟨_, _, _, _, K⟩ := G.2
  have := NoZeroDivisors.to_isDomain (ZeroFreePolydisc T (ResidueField V))
  have := NoZeroDivisors.to_isDomain (ZeroFreePolydisc T ℂ)
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.is_integral_over_top⟩
  have i : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot (τ : T.R →+* ZeroFreePolydisc T ℂ)).2
    (Ideal.eq_bot_of_comap_eq_bot (R := m.A ⊤ ⊤) (eq_bot_iff.2 fun a h => by
      obtain ⟨b, d, k, l⟩ := K.continuous_at_gram_of_coordinates (m.mem_of_mem_function_space a.2)
      have : τ (b • d.1) = 0 := l ▸ h
      rw [map_smul, smul_eq_zero] at this
      exact Subtype.ext (l.trans (by rw [this.resolve_right fun z => k ((weighted_polynomial_degree d).2.1 (z ▸ jacobian_criterion_of_coordinate_powers_zero_left)), zero_smul]; rfl))))
  let a := algebraMap (ZeroFreePolydisc T ℂ) (FractionRing (ZeroFreePolydisc T ℂ))
  have i' : Function.Injective a := IsFractionRing.injective _ _
  have := RingHom.ker_isPrime (reduce_power_series (σ := Fin (T.n + 1)) V)
  obtain ⟨W, k⟩ := dist_le_of_observable_family_close.T.exists_alg_closed_valuation_extension (f := a.comp (complex_power_series_subring V _).subtype) (i'.comp Subtype.val_injective) (RingHom.ker (reduce_power_series V))
  replace k : ∀ F, CompatibleRingLift V F → a F ∈ W ∧ (W.valuation (a F) < 1 ↔ WeightedIrreducibilityBounds V F) := fun F h =>
    (k ⟨F, compatible_lift_iff_mem_range.1 h⟩).imp_right fun e => e.trans (smod_iff_pow_dvd_sub _).symm
  let l : T.Ω →+* _ := IsFractionRing.lift (g := a.comp (τ : T.R →+* ZeroFreePolydisc T ℂ)) (i'.comp i)
  have e : ∀ f, l (T.ι f) = a (τ f) := IsFractionRing.lift_algebraMap _
  have r : ∀ f, CompatibleRingLift V (τ f) → T.ι f ∈ W.comap l ∧ ((W.comap l).valuation (T.ι f) < 1 ↔ WeightedIrreducibilityBounds V (τ f)) := fun f h => by
    rw [dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3, ValuationSubring.mem_comap, e]; exact k _ h
  refine ⟨W.comap l, ⟨fun b => (r _ (weighted_polynomial_degree b).1).imp_right fun e => e.trans (weighted_polynomial_degree b).2, r⟩, fun f f' u h h' n => ?_⟩
  rw [dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3, map_div₀, e, e, ← mul_div_mul_left _ _ ((map_ne_zero_iff a i').2 fun z : u = 0 => n (by simpa [z] using jacobian_criterion_of_coordinate_powers_zero_left)),
    ← map_mul, ← map_mul, map_div₀, bounded_doubled_coordinates (k _ h').1 (mt (k _ h').2.1 n), div_one]
  exact (k _ h).2
theorem scale_bounds_2 (G : PairedRepresentationBounds m V p) (b : Int_100 s g Φ) (k : ∀ f, constantCoeff (τ f) = T.ev x f) {μ : ZeroFreePolydisc T ℂ} (u : constantCoeff μ = t)
    (c : valuation_relation_condition m V (t • s • g • x) I' τ') (d : T.ideal_tuple_condition j f) (h : CompatibleRingLift V (τ' f)) : ((∀ i, CompatibleRingLift V (τ (Φ (m.z i)) * μ)) → CompatibleRingLift V (τ (Φ f) * μ ^ j)) ∧
      ((∀ i, τ (Φ (m.z i)) * μ ∈ bounded_power_series_subring V _) → τ (Φ f) * μ ^ j ∈ bounded_power_series_subring V _) := by
  let ψ : T.R →+* ZeroFreePolydisc T ℂ := τ.comp (Φ : T.R →ₐ[Alg_100] T.R)
  let σ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ := { exists_ring_maps_with_nilpotent_images ψ μ with commutes' := fun a => (refinement_eq_mul_pow ψ μ (algebra_map_mem_level_zero a)).trans (by simp [ψ]) }
  have e : ∀ f, constantCoeff (σ f) = T.ev (t • s • g • x) f := fun f => (Polynomial.hom_eval₂ _ ψ constantCoeff μ).trans (by
    rw [u, show constantCoeff.comp ψ = (T.ev (s • g • x) : T.R →+* ℂ) from RingHom.ext fun f => (k _).trans (b x f)]; exact eval_weight_polynomial f _ t)
  obtain ⟨k, ⟨a, l, v⟩, r⟩ := c
  have z : ∀ i, σ (m.z i) = τ (Φ (m.z i)) * μ := fun i => (refinement_eq_mul_pow ψ μ (m.map_zeta_ratio_inv_action i)).trans (by rw [pow_one]; rfl)
  rw [show τ (Φ f) * μ ^ j = _ from (refinement_eq_mul_pow ψ μ d).symm.trans (fg_adjoin_and_is_transcendence_basis T m V p G a l _ I' τ' (eva_108 v).1 r _ σ e f)]
  have q := hasSubst_of_constantCoeff_zero (a := fun b => σ (m.z (I' b)) - C (T.ev (t • s • g • x) (m.z (I' b)))) fun b => by simp [e]
  exact ⟨fun y => (subst_preserves_irreducibility_bounds q fun i => compatible_ring_lift_subst (z _ ▸ y _) (compatible_ring_lift_const (k.1 _))).1 h,
    fun y => subst_mem_bounded_power_series q (fun i => sub_mem (z _ ▸ y _) (constant_mem_bounded_series (k.1 _))) h⟩
theorem extension_coordinate_eq_1 (b : Int_100 s g Φ) (b' : Int_100 s β Φ') (l : β * γ * g⁻¹ ∈ m.Γ) (i : m.κ) : T.ρ γ (Φ (m.z i)) = Φ' (m.z i) := eq_of_agree_on_eigenvectors fun x => by
  rw [eval_action, b, b', ← eventually_exists_fixed_witness (m.mem_subgroup_space_of_mem_top i) l]; simp only [T.adjoint_commutator_estimate, mul_smul, inv_smul_smul, smul_inv_smul]
theorem trans (ge : product_locus_dimension_bound_1) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (b : Int_100 s g Φ) (b' : Int_100 s β Φ') (q : β * η = η' * g) (k : preserves_product_and_polynomial m V (.zpowers η))
    (k' : preserves_product_and_polynomial m V (.zpowers η')) (c : valuation_relation_condition m V x I τ) (c' : valuation_relation_condition m V (η • x) I' τ') (o : m.WittCoordinateLift V (s • g • x)) (W : DifferentialHeightData m V τ w)
    (h : ∀ i, CompatibleRingLift V (τ' (Φ' (m.z i))) ∧ ∀ l, WeightedIrreducibilityBounds V (τ' (symplectic_similitude_restriction p Φ' i l))) :
    (∀ i, CompatibleRingLift V (τ (Φ (m.z i)))) ∧ FinitaryPlaceInvolution m V p Φ w ∧ DualLieFrames m V p Φ' (bilinear_operation_bound (T.ρ η⁻¹) w) := by
  replace k := k _ (inv_mem (Subgroup.mem_zpowers η))
  replace k' := k' _ (Subgroup.mem_zpowers η')
  have a := value_direct_sum_ge_log_card G (mem_realization_of_norm_le_one η) c.2.2.1 ((one_smul ℂˣ (η • x)).symm ▸ c') (k.2 x I τ c)
  let Θ := Φ'.trans (T.ρ η⁻¹)
  have hΘ : ∀ f, T.ρ η⁻¹ (Φ' f) = Θ f := fun _ => rfl
  have θ : Int_100 s (η' * g) Θ := fun y f => by rw [← q, AlgEquiv.trans_apply, eval_action, b', inv_inv, mul_smul]
  have e : ∀ f, Θ (T.ρ η' f) = Φ f := fun f => eq_of_agree_on_eigenvectors fun y => by rw [θ, b, mul_smul, ← T.adjoint_commutator_estimate, T.eval_smul_transform]
  have o : m.WittCoordinateLift V (s • (η' * g) • x) := by rw [mul_smul, ← T.adjoint_commutator_estimate]; exact (k'.1.2 _).2 o
  have a1 : ∀ i, CompatibleRingLift V (τ (Θ (m.z i))) := fun i => (a _).1 (h i).1
  have a2 := fun i l => (a _).2 ((h i).2 l)
  have t1 : ∀ f, constantCoeff (τ (Θ f)) = _ := fun f => (c.2.2.1 _).trans (θ x f)
  have t2 : ∀ f, constantCoeff (τ (T.ρ η⁻¹ f)) = T.ev (η • x) f := fun f => (c.2.2.1 _).trans (by rw [eval_action, inv_inv])
  obtain ⟨i, u⟩ := exists_transform_lift_2 o
  have F : DualLieFrames m V p Φ' (bilinear_operation_bound (T.ρ η⁻¹) w) := ⟨integrality_criterion_action G k.1 W.1, fun i => mem_pullback_iff.2 (W.2 _ (a1 i)).1, ⟨i, bounded_doubled_coordinates (mem_pullback_iff.2 (W.2 _ (a1 i)).1) fun z =>
    (valuation_transform_lt_one_iff.1 z).ne (valuation_eq_one_of_constant_coeff W (a1 i) (t1 _ ▸ u))⟩, fun i l => valuation_transform_lt_one_iff.2 ((W.2 _ (compatible_lift_of_weighted_bounds (a2 i l))).2.2 (a2 i l))⟩
  have gb : m.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) := fun r => by
    simpa only [mem_pullback_iff, valuation_transform_lt_one_iff, hΘ, e] using integrality_criterion_action G k'.1 (F.section_of_specialization ge weighted_polynomial_degree G b').2.1 r
  simp only [map_sub, map_mul, map_pow, hΘ] at a2
  have v : V.valuation (T.ev (η • x) (m.z i)) = 1 := by
    obtain ⟨l, v⟩ := exists_transform_lift_2 c'.1
    have := a2 l i 0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul constantCoeff, map_pow constantCoeff, t2 (m.z _)] at this
    exact (valuation_one_of_comparison G.1.ne_zero this (a1 l 0) (c'.1.1 i) (t1 _ ▸ u) v).2
  have n : τ (Θ (m.z i)) * (τ (Θ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (t1 _ ▸ (is_unit_at_iff_valuation_eq_one.1 u).1)
  have n1 : CompatibleRingLift V (τ (Θ (m.z i)))⁻¹ := compatible_lift_of_mul (a1 i) (t1 _ ▸ u) (n ▸ compatible_lift_iff_mem_range.2 (one_mem _))
  let μ := τ (T.ρ η⁻¹ (m.z i)) ^ p * (τ (Θ (m.z i)))⁻¹
  have μ1 : CompatibleRingLift V μ := compatible_ring_lift_mul (prime_pow_mem_bounded_series (prime_valuation_lt_one G) (k.2 x I τ c i)).1 n1
  have mu_ne_zero : V.valuation (constantCoeff μ) = 1 := by simp [μ, t1, t2, u, v, -map_inv]
  obtain ⟨J, σ, c2⟩ := (weighted_polynomial_degree T m V p G _).1 (o.exists_adjoin_coeffs_of_valuation_cover (t := .mk0 _ (is_unit_at_iff_valuation_eq_one.1 mu_ne_zero).1) mu_ne_zero)
  have d : ∀ j, ∀ f ∈ m.A V ⊤, T.ideal_tuple_condition j f → τ (Φ f) * μ ^ j ∈ bounded_power_series_subring V _ := fun j f r d => e f ▸ (scale_bounds_2 G θ c.2.2.1 rfl c2 (ideal_tuple_condition_action d)
    (compatible_lift_of_generators (σ.comp (T.ρ η')) (k'.2 _ J σ c2) r)).2 fun l => by
      convert add_mem (mem_bounded_series_of_weighted_bounds (weighted_bounds_mul (a2 l i) n1)) (prime_pow_mem_bounded_series (prime_valuation_lt_one G) (k.2 x I τ c l)) using 1
      linear_combination (τ (T.ρ η⁻¹ (m.z l)) ^ p) * n
  have z : ∀ i, CompatibleRingLift V (τ (Φ (m.z i))) := fun i => compatible_lift_of_mul μ1 mu_ne_zero (by simpa [mul_comm] using (d 1 _ (m.coordinate_mem_of_irreducible_chart V i) (m.map_zeta_ratio_inv_action i)).1)
  have projective_filtration_family : ∀ r : m.A V ⊤, CompatibleRingLift V (τ (Φ r.1)) := fun r => compatible_lift_of_generators (τ.comp (Φ : T.R →ₐ[Alg_100] T.R)) z r.2
  refine ⟨z, ⟨W.1, gb, _, exi_136 I, balancing_mem_and_ideal_condition, fun j r l y n => (gb _).2.1 (valuation_transform_lt_one_iff.2 ((W.2 _ (projective_filtration_family _)).2.2 ?_))⟩, F⟩
  have μ2 := compatible_lift_iff_mem_range.2 (pow_mem (compatible_lift_iff_mem_range.1 μ1) j)
  refine ((weighted_irreducibility_mul_iff (projective_filtration_family _) μ2).1 (weighted_bounds_of_independent_sum G c _ (fun n => d j _ (r n).2 (l n)) ?_ n)).resolve_right (nsmul_eq_zero_iff_mem_lattice (by simp [mu_ne_zero]))
  convert weighted_bounds_mul ((W.2 _ ?_).2.1 y) μ2 using 1
  · simp only [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [map_sum]
    exact compatible_lift_iff_mem_range.2 (sum_mem fun n _ => map_mul τ _ _ ▸ compatible_lift_iff_mem_range.1 (compatible_ring_lift_mul (projective_filtration_family _) ((weighted_polynomial_degree T m V p G x).2 I τ c ⟨_, (balancing_mem_and_ideal_condition n).1⟩).1))
theorem compatible_ring_lift_of_generator_lifts (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (exists_bezout_on_zero_locus : compatible_ring_lift_of_mul_pow) (residue_approximation_of_discrete_norm : valued_extension_condition_9) (G : PairedRepresentationBounds m V p) (n : reindex_sigma_of_admissible m m g⁻¹ < 2 * p ^ T.n) (b : Int_100 s g Φ) (c : valuation_relation_condition m V x I τ)
    (r : m.cartier_image_condition Alg_100 x) (z : ∀ i, CompatibleRingLift V (τ (Φ (m.z i)))) (W : DifferentialHeightData m V τ w) (h : FinitaryPlaceInvolution m V p Φ w) (a : f ∈ m.B V (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ))
    (d : T.ideal_tuple_condition j f) : CompatibleRingLift V (τ f) := by
  replace weighted_polynomial_degree := fun a h => compatible_lift_iff_mem_range.1 ((weighted_polynomial_degree T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨u, v, _, μ, l, h⟩ := h
  obtain ⟨i, o⟩ := exists_coordinate_valuation_one G u
  obtain ⟨e, k, k', d1, d2, q, y⟩ := primitive_extension_bound G n l l (m.sum_smul_div_pow_mem.1 a).1 ((ThetaLevelHypotheses _).pow_mem (mem_span_of_mem_bounded inf_le_left (m.mem_subgroup_space_of_mem_top i)) j) d (ideal_tuple_pow i j) rfl
  replace y := y s Φ b
  have cont_diff_at_smul_fderiv_apply : ∀ k : _ → m.A V ⊤, τ (∑ a, Φ (k a).1 * μ a) ∈ complex_power_series_subring V _ := fun k => map_sum τ _ _ ▸ sum_mem fun a _ => map_mul τ _ _ ▸
    mul_mem (compatible_lift_iff_mem_range.1 (compatible_lift_of_generators (τ.comp (Φ : T.R →ₐ[Alg_100] T.R)) z (k a).2)) (weighted_polynomial_degree _ (l a).1)
  set D := ∑ a, Φ (k a).1 * μ a
  have padic_field_derivation : τ D ≠ 0 := fun t => have t := (W.2 D (compatible_lift_iff_mem_range.2 (cont_diff_at_smul_fderiv_apply k))).2.2 (t ▸ jacobian_criterion_of_coordinate_powers_zero_left); q (h e k d1 t) (h e k' d2 (by
    simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, o, one_pow, one_mul] using homogeneous_system_change_of_basis (map_mem_valuation_subring_of_integrality u a) t))
  have D1 : τ f * τ D ∈ complex_power_series_subring V _ := by
    rw [← map_mul, ← map_mul, ← map_neg] at y
    rw [← map_mul, local_inclusion_injective y, map_neg, map_mul]; exact neg_mem (mul_mem (weighted_polynomial_degree _ (pow_mem (m.coordinate_mem_of_irreducible_chart V i) j)) (cont_diff_at_smul_fderiv_apply k'))
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := (m.sum_smul_div_pow_mem.1 a).2
  have := NoZeroDivisors.to_isDomain (ZeroFreePolydisc T ℂ)
  refine exists_bezout_on_zero_locus V _ _ (τ (D ^ P.natDegree)) (by simp [padic_field_derivation]) (fun a => ⟨(residue_approximation_of_discrete_norm T m V p G x I τ c).1 r _ a, (residue_approximation_of_discrete_norm T m V p G x I τ c).1 r _ a⟩) fun N => ?_
  rw [← map_pow, ← Polynomial.aeval_X_pow (R := m.A V ⊤) f, ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) BinaryPolynomial_1,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ scaled_corrections_mem_valuation_subring)), map_sum, Finset.mul_sum]
  refine compatible_lift_iff_mem_range.2 (sum_mem fun a t => ?_)
  obtain ⟨a', t⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 t)
  convert mul_mem (mul_mem (weighted_polynomial_degree _ ((Polynomial.X ^ N %ₘ P).coeff a).2) (pow_mem D1 a)) (pow_mem (cont_diff_at_smul_fderiv_apply k) a') using 1
  rw [t, Subring.smul_def, smul_eq_mul]; simp only [map_mul, map_pow]; ring
theorem valuation_symplectic_eval_lt_one (p0 : p ≠ 0) (b : Int_100 s g Φ) (h : NondegenerateThetaFrame m V p x (g • x)) (k : ∀ i, T.ev x (e * Φ (m.z i)) ∈ V) (i l : m.κ) :
    V.valuation (T.ev x (e * symplectic_similitude_restriction p Φ i l)) < 1 := by
  obtain ⟨-, u, h⟩ := h
  convert V.valuation.map_sub_lt (homogeneous_system_change_of_basis (k l) (h i)) (homogeneous_system_change_of_basis (k i) (h l)) using 2
  simp only [map_mul, map_sub, map_pow, b _ _, PadicComplexRealization.eval_chart_coordinate]; ring
theorem FilteredValuationUnit.dependent_pair_germ_bound (S : FilteredValuationUnit m V e w (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ)) (G : PairedRepresentationBounds m V p) (integral_field_realization_norm_of_coords : weighted_residue_transform) (b : Int_100 s g Φ) (F : DualLieFrames m V p Φ w) :
    ∃ N : ℕ, ∀ i, e ^ N * Φ (m.z i) ∈ m.B V ⊥ := by
  choose N k using fun i => S.exists_uniform_valuation_bound_of_is_algebraic G integral_field_realization_norm_of_coords (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top i)) (F.mem i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨a, t⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [t, pow_add, mul_assoc]; exact constantZero_1 (mul_mem (pow_mem S.mem a) (k i))
theorem valuation_eval_unit_smul (d : T.ideal_tuple_condition j f) (u : V.valuation t.1 = 1) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) := by
  rw [show T.ev (t • x) f = _ from d t x]; simp [u]

theorem pow_le_pow_of_exponent_bound (integral_field_realization_norm_of_coords : weighted_residue_transform) (ge : product_locus_dimension_bound_1) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (galois_valuation_estimate : matrix_descent_1) (exists_bezout_on_zero_locus : compatible_ring_lift_of_mul_pow) (residue_approximation_of_discrete_norm : valued_extension_condition_9) : exists_symplectic_action_with_shift := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ Δ B a b fx c r exi_145 h
  have ⟨_, _, _, _, K⟩ := G.2
  obtain ⟨S, -, hS⟩ := B.2
  let Y : T.G → Set T.X := fun t => {y | ∃ η η' γ, ∃ u : ℂˣ, preserves_product_and_polynomial m V (.zpowers η) ∧ preserves_product_and_polynomial m V (.zpowers η') ∧ t * γ ∈ 𝓗 ∧
    NondegenerateThetaFrame m V p (η • x) (η' • x) ∧ γ ∈ m.Γ ∧ t * γ * η = η' * δ ∧ V.valuation u.1 = 1 ∧ y = u • γ • η • x}
  have transform_point : ∀ t, ∀ y ∈ Y t, m.WittCoordinateLift V y := by
    rintro t _ ⟨η, η', γ, u, -, -, -, f, l, -, v, rfl⟩
    exact (f.1.smul l).exists_adjoin_coeffs_of_valuation_cover v
  obtain ⟨t, d⟩ : ∃ t, ∀ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) → a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := by_contra fun n => by
    choose f f1 f2 using fun t => show ∃ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) ∧ a ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ from
      by_contra fun z => n ⟨t, fun a k => by_contra fun l => z ⟨a, k, l⟩⟩
    have := K.linear_dependence_of_minpoly_degree_bound
    obtain ⟨t, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (exi_145 (∏ t ∈ S, f t) fun η l u v => by
      obtain ⟨η', k, k', q, z⟩ := h η l
      obtain ⟨t, t1, t2⟩ := hS _ q
      have y : _ ∈ Y t := ⟨η, η', _, u, k, k', by simpa using q, z, t2, by group, v, rfl⟩
      rw [← eventually_exists_fixed_witness (m.mem_of_mem_function_space (∏ t ∈ S, f t).2) t2, T.adjoint_commutator_estimate, ← Finset.mul_prod_erase S f t1, MulMemClass.coe_mul, map_mul (T.ev _)]
      exact small (f1 t _ y) (m.eval_mem_of_generators_mem_1 (transform_point t _ y).1 _ (Subtype.property _)))
    exact f2 t k
  have evaluate_at := integral_realization_translate b t
  set chart_apply_one_add_smul_ad := Φ.trans (T.ρ (t⁻¹ * δ))
  have mv : ∀ {η η' γ : T.G}, t * γ * η = η' * δ → s • t • γ • η • x = η' • x := fun q => by
    rw [← mul_smul t, ← mul_smul (t * _), q, mul_smul, ← T.adjoint_commutator_estimate, fx]
  obtain ⟨w₀, F₀, k₀⟩ := height_data_reindex G evaluate_at (Y t) (fun y k => ⟨transform_point t y k, by
    obtain ⟨η, η', γ, u, -, k', -, f, l, q, v, rfl⟩ := k
    have o := ((k' _ (Subgroup.mem_zpowers η')).1.2 x).2 c.1
    refine ⟨by rw [T.adjoint_commutator_estimate, smul_comm s u, mv q]; exact o.exists_adjoin_coeffs_of_valuation_cover v, fun i n => ?_⟩
    rw [valuation_eval_unit_smul (similitude_restriction_mem_intersection evaluate_at i n).1 v, ← one_mul (symplectic_similitude_restriction p chart_apply_one_add_smul_ad i n)]
    obtain ⟨f, u, z⟩ := f
    refine valuation_symplectic_eval_lt_one G.1.ne_zero evaluate_at ⟨f.smul l, u * s, fun i => ?_⟩ (fun i => by rw [one_mul, evaluate_at, mv q]; exact o.1 i) i n
    rw [mul_assoc, ← PadicComplexRealization.eval_chart_coordinate, mv q, eventually_exists_fixed_witness (m.mem_subgroup_space_of_mem_top i) l]; exact z i⟩) d
  have packing_polynomial_bound : t ∈ 𝓗 := by
    obtain ⟨_, ⟨_, _, γ, _, -, -, q, -, l, -⟩, -⟩ := k₀ 1 (one_mem _) (by simp)
    simpa using (B.1 _ q _ (inv_mem l)).2
  obtain ⟨e, S₀⟩ := (F₀.exists_approx_of_decomposition_invariant G (lie_102 B packing_polynomial_bound).1 evaluate_at (F₀.section_of_specialization ge weighted_polynomial_degree G evaluate_at)).coefficient_property_of_finite_expansion F₀.integral_and_residue_independent (arithmetic_family_mem t) inf_le_left
  obtain ⟨_, ⟨η, η', γ, u, k, k', h_arg_10430, f, l, q, v, rfl⟩, e1⟩ := k₀ e (constantZero_1 S₀.mem) S₀.one
  obtain ⟨j, period_pairing_sequence⟩ := S₀.dg
  rw [valuation_eval_unit_smul period_pairing_sequence v] at e1
  obtain ⟨I', τ', c'⟩ := (weighted_polynomial_degree T m V p G _).1 f.1
  let Φ' := chart_apply_one_add_smul_ad.trans (T.ρ γ⁻¹)
  have b' : Int_100 s (t * γ) Φ' := fun y f => by rw [AlgEquiv.trans_apply, eval_action, evaluate_at, inv_inv, mul_smul]
  have key : ∀ w, DifferentialHeightData m V τ w → (∀ i, CompatibleRingLift V (τ (Φ (m.z i)))) ∧ FinitaryPlaceInvolution m V p Φ w ∧ DualLieFrames m V p Φ w := fun w W => by
    obtain ⟨z, J, F⟩ := trans ge weighted_polynomial_degree G b b' q k k' c c' (fx.symm ▸ c.1) W fun i => ⟨(S₀.compatible_lift_of_unit_eval G integral_field_realization_norm_of_coords weighted_polynomial_degree (action_preserves_valuation_ideal G c' l) e1
      (fixed_of_conjugate_fixed evaluate_at (m.mem_subgroup_space_of_mem_top i)) (F₀.mem i)).1, fun n => by
        simpa [Φ', m.mem_subgroup_space_of_mem_top _ _ (inv_mem l), -map_inv] using (S₀.compatible_lift_of_unit_eval G integral_field_realization_norm_of_coords weighted_polynomial_degree (action_preserves_valuation_ideal G c' l) e1 (similitude_restriction_mem_intersection evaluate_at i n).2 (mem_image_iff_mul_vec_mem (F₀.fr i n))).2 (F₀.fr i n)⟩
    have o := fun i => (W.2 _ (z i)).1
    obtain ⟨γ', l', q', y⟩ := lift_unique_of_jacobian G B a h_arg_10430 b b' J (F.section_of_specialization ge weighted_polynomial_degree G b')
    refine ⟨z, J, W.1, o, ⟨I 0, valuation_eq_one_of_constant_coeff W (z _) (by rw [c.2.2.1, b, fx]; exact eq_zero_of_pairing_vanishes G c)⟩, fun i n => y _ _ (similitude_restriction_mem_intersection b i n).2 (similitude_restriction_mem_intersection b i n).1 ?_ ?_⟩
    · simp only [map_sub, map_mul, map_pow]
      exact sub_mem (mul_mem (o i) (pow_mem (mixed_monomial_reconstruction W.1 n) p)) (mul_mem (o n) (pow_mem (mixed_monomial_reconstruction W.1 i) p))
    · simpa only [map_sub (T.ρ γ'), map_mul (T.ρ γ'), map_pow (T.ρ γ'), extension_coordinate_eq_1 b b' q', m.mem_subgroup_space_of_mem_top _ _ l'] using F.fr i n
  have iA := fun a h => ((weighted_polynomial_degree T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨w, W, -⟩ := valuation_div_lt_one_iff weighted_polynomial_degree G c
  refine ⟨⟨⟨c, r⟩, ⟨b, fx⟩, fun i => ⟨(key w W).1 i, fun n => (W.2 _ ?_).2.1 ((key w W).2.2.fr i n)⟩⟩, fun w W => ?_⟩
  · rw [map_sub, map_mul, map_mul]
    exact compatible_ring_lift_subst (compatible_ring_lift_mul ((key w W).1 i) (iA _ (pow_mem (m.coordinate_mem_of_irreducible_chart V n) p))) (compatible_ring_lift_mul ((key w W).1 n) (iA _ (pow_mem (m.coordinate_mem_of_irreducible_chart V i) p)))
  obtain ⟨z, J, F⟩ := key w W
  obtain ⟨N, lie_adjoint_matrix⟩ := S₀.dependent_pair_germ_bound G integral_field_realization_norm_of_coords evaluate_at F₀
  have H : ∀ f ∈ m.B V ⊥, T.ρ η⁻¹ (T.ρ γ⁻¹ f) ∈ m.B V ⊥ := fun f y =>
    ((k _ (inv_mem (Subgroup.mem_zpowers η))).1.1 _).2 (convergent_power_series (inv_mem l) y)
  set e₁ := T.ρ η⁻¹ (T.ρ γ⁻¹ (e ^ N)) with he
  have e2 : ∀ i, e₁ * Φ (m.z i) ∈ m.B V ⊥ := fun i => by
    let Θ : T.R →+* T.R := Φ'.trans (T.ρ η⁻¹)
    have := m.integral_elem_map (m' := m) (exists_ring_maps_with_nilpotent_images Θ e₁) (fun a y => bracket_mem_bot_right.1 (m.generated_subring_le (S := (m.B V ⊥).comap (exists_ring_maps_with_nilpotent_images Θ e₁)) (fun a y => by
      rw [Subring.mem_comap, refinement_eq_mul_pow _ _ (algebra_map_mem_level_zero a)]; simpa [Θ] using m.top_bound_le_subgroup_bound bot_le (m.derivation_variable_mem_supported y)) (fun i => by
      rw [Subring.mem_comap, refinement_eq_mul_pow _ _ (m.map_zeta_ratio_inv_action i), pow_one, mul_comm]; simpa [he, Θ, Φ'] using H _ (lie_adjoint_matrix i)) y))
      (bracket_mem_bot_right.1 (((k' _ (Subgroup.mem_zpowers η')).1.1 _).2 (m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart V i))))
    rw [refinement_eq_mul_pow _ _ (ideal_tuple_condition_action (m.map_zeta_ratio_inv_action i)), pow_one, mul_comm] at this
    convert bracket_mem_bot_right.2 this using 2
    exact eq_of_agree_on_eigenvectors fun y => ((eval_action _ _ (Φ' _)).trans (by rw [b', b, inv_inv, ← mul_smul (t * γ), q, mul_smul, ← T.adjoint_commutator_estimate, T.eval_smul_transform])).symm
  obtain ⟨e₂, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := exists_prime_le_of_derivative_det_not_mem (H := m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) inf_le_left (H _ (constantZero_1 (pow_mem S₀.mem N))) (T.ev x : T.R →+* ℂ)
    (fun _ => PadicComplexRealization.eval_mem_of_generators_mem c.1.1) (by simp [eval_action, e1, -map_inv])
  obtain ⟨j₂, lift_compatibility_of_intertwining⟩ := lift_compatibility_of_intertwining _ (ideal_tuple_condition_action (ideal_tuple_condition_action (total_degree_pow_le_of_mul_le period_pairing_sequence N)))
  have polynomial_bound_of_joint_filtration : ∀ i, e₂ * Φ (m.z i) ∈ m.B V (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) := fun i => m.sum_smul_div_pow_mem.2 ⟨(ThetaLevelHypotheses _).mul_mem (m.sum_smul_div_pow_mem.1 g1).1 (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top i)),
    bracket_mem_bot_right.1 (level_subgroup_of_matrix_and_polynomial ((m.B V ⊥).toAddSubmonoid.comap (AddMonoidHom.mulRight (Φ (m.z i)))) fun γ l a y => show _ * a * _ ∈ m.B V ⊥ by
      rw [mul_right_comm, ← fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top i) γ l, ← map_mul]; exact mul_mem (convergent_power_series l.1 (e2 i)) y)⟩
  obtain ⟨χ, h_cont_100, h_mem_1217⟩ := (PadicComplexRealization.witt_coordinate_lift_iff.1 c.1).2
  have decode_assignment := mul_mem g1 (prod_mem (t := χ.support) fun i _ => polynomial_bound_of_joint_filtration i)
  have E2 := total_degree_mul_le_of_add_le lift_compatibility_of_intertwining (ideal_tuple_condition_sum_prod χ.support fun i _ => total_degree_mul_le_of_add_le lift_compatibility_of_intertwining ((ideal_tuple_map b).2 (m.map_zeta_ratio_inv_action i)))
  obtain ⟨e₃, S₃⟩ := (F.exists_approx_of_decomposition_invariant G (lie_102 B a).1 b J).coefficient_property_of_finite_expansion W.1 (arithmetic_family_mem δ) inf_le_left
  obtain ⟨n, h, h1, u, u1, h2, mem_subfield_of_algebraic_sequence, h3⟩ := S₃.homogeneous_descent_of_ratio_generation G galois_valuation_estimate c decode_assignment E2
  have hB := sub_mem (mul_mem (m.top_bound_le_subgroup_bound inf_le_left u1) decode_assignment) (m.top_bound_le_subgroup_bound inf_le_left h1)
  refine ⟨n, h, h1, h2, ?_, fun y v o => ?_⟩
  · have := (W.2 _ (by
      rw [map_sub, map_mul]; exact compatible_ring_lift_subst (compatible_ring_lift_mul (iA _ u1) (compatible_ring_lift_of_generator_lifts weighted_polynomial_degree exists_bezout_on_zero_locus residue_approximation_of_discrete_norm G (lie_102 B a).1 b c r z W J decode_assignment E2)) (iA _ h1))).2.1 h3 0
    rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, Valuation.map_sub_swap] at this
    refine mab_100 ?_ this
    replace g2 : V.valuation (T.ev x e₂) = 1 := g2
    simp only [map_mul, map_prod, mem_subfield_of_algebraic_sequence, g2, b _ _, fx, one_mul]
    exact Finset.prod_eq_one h_mem_1217
  have t := fun i => PadicComplexRealization.eval_mem_of_generators_mem o.1.1 (polynomial_bound_of_joint_filtration i)
  have := mab_100 v (map_sub (T.ev y) _ _ ▸ o.2 _ hB h3)
  simp only [map_mul (T.ev y) u, map_mul (T.ev y) e₂ (∏ _ ∈ _, _), map_prod (T.ev y)] at this
  have P := prod_mem (t := χ.support) fun i _ => t i
  obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one (PadicComplexRealization.eval_mem_of_generators_mem o.1.1 g1) P (valuation_eq_one_of_mul_eq_one (m.eval_mem_of_generators_mem_1 o.1.1 _ u1) (mul_mem (PadicComplexRealization.eval_mem_of_generators_mem o.1.1 g1) P) this).2
  simp only [map_mul (T.ev y), b _ _] at t v2
  refine ⟨PadicComplexRealization.witt_coordinate_lift_iff.2 ⟨fun i => mem_of_valuation_one_of_mul_mem v1 (t i), χ, h_cont_100, fun i y => valuation_mul_of_left_eq_one v1 ▸ ?_⟩, e₂, g1, v1, polynomial_bound_of_joint_filtration⟩
  rw [← Finset.mul_prod_erase _ _ y] at v2
  exact (valuation_eq_one_of_mul_eq_one (t i) (prod_mem fun i _ => t i) v2).1

end finite_scale_index.analytic_index_list_1
