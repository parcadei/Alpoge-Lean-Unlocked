import P.ExistsRingMapsWithNilpotentImages_M75136

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open MvPowerSeries IsLocalRing finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open matrix_coordinate_polynomial (IsRationalIsomorphismWithDenominators)

theorem pderiv_map_1 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem prime_dvd_coeff_of_translate_zero {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (eq_zero_of_mem_stable_ideal (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : InvariantTensorStabilizer T} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}
theorem weighted_bounds_iff_residue_zero {σ : Type} (F : MvPowerSeries σ V) : WeightedIrreducibilityBounds V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (smod_iff_pow_dvd_sub ⟨_, F, rfl⟩).trans (by rw [residue_series_map])
theorem compatible_ring_lift_pderiv {σ : Type} {F : MvPowerSeries σ ℂ} (h : CompatibleRingLift V F) (i : σ) : CompatibleRingLift V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem jacobian_criterion_of_coordinate_powers_zero_left {σ : Type} : WeightedIrreducibilityBounds V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem weighted_bound_const {σ : Type} {c : ℂ} (h : V.valuation c < 1) : WeightedIrreducibilityBounds V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def bounded_power_series_subring (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | CompatibleRingLift V F ∧ ∀ b, WeightedIrreducibilityBounds V (pderiv b F)}
  mul_mem' a b := ⟨compatible_ring_lift_mul a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact jacobian_criterion_add (by rw [mul_comm]; exact weighted_bounds_mul (b.2 i) a.1) (by rw [mul_comm]; exact weighted_bounds_mul (a.2 i) b.1)⟩
  one_mem' := ⟨compatible_lift_iff_mem_range.2 (one_mem _), fun i => by simpa using jacobian_criterion_of_coordinate_powers_zero_left⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact jacobian_criterion_add (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨compatible_lift_iff_mem_range.2 (zero_mem _), fun i => by simpa using jacobian_criterion_of_coordinate_powers_zero_left⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using weighted_bounds_subst jacobian_criterion_of_coordinate_powers_zero_left (a.2 i)⟩
theorem constant_mem_bounded_series {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ bounded_power_series_subring V σ := ⟨compatible_ring_lift_const h, fun i => by simpa using jacobian_criterion_of_coordinate_powers_zero_left⟩
theorem mem_bounded_series_of_weighted_bounds {σ : Type} {F : MvPowerSeries σ ℂ} (h : WeightedIrreducibilityBounds V F) : F ∈ bounded_power_series_subring V σ := ⟨compatible_lift_of_weighted_bounds h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem prime_pow_mem_bounded_series {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : CompatibleRingLift V F) : F ^ p ∈ bounded_power_series_subring V σ :=
  ⟨compatible_lift_iff_mem_range.2 (pow_mem (compatible_lift_iff_mem_range.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact weighted_bounds_mul (weighted_bound_const l) (compatible_ring_lift_mul (compatible_lift_iff_mem_range.2 (pow_mem (compatible_lift_iff_mem_range.1 h) _)) (compatible_ring_lift_pderiv h i))⟩
theorem prime_valuation_lt_one (G : PairedRepresentationBounds m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.derivation_of_leibniz_1.1
theorem eq_zero_of_pairing_vanishes (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.eval_mem_of_generators_mem_1 (K := ⊤) c.1.1
  simp only [transfer_derivation_bounds, map_mul (T.ev x)] at u
  exact (valuation_eq_one_of_mul_eq_one (c.1.1 _) (e _ (relation_mem_top_algebra G I)) (valuation_eq_one_of_mul_eq_one (e _ (m.mem_submonoid_of_conjugate_period_lattice V a)) (mul_mem (c.1.1 _) (e _ (relation_mem_top_algebra G I))) u).2).1
def exi_136 (I : FiniteRelationWitnesses m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem balancing_mem_and_ideal_condition (a : Fin T.n → Fin p) : exi_136 I a ∈ m.A V ⊤ ∧ T.ideal_tuple_condition (∑ _ : Fin T.n, p) (exi_136 I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.coordinate_mem_of_irreducible_chart V _) _) (pow_mem (m.coordinate_mem_of_irreducible_chart V _) _), ideal_tuple_condition_sum_prod _ fun b _ => by
    simpa using total_degree_mul_le_of_add_le (ideal_tuple_pow (I 0) (p - a b)) (ideal_tuple_pow (I b.succ) (a b))⟩
theorem weighted_bounds_of_independent_sum (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (F : (Fin T.n → Fin p) → ZeroFreePolydisc T ℂ) (h : ∀ a, F a ∈ bounded_power_series_subring V _)
    (e : WeightedIrreducibilityBounds V (∑ a, F a * τ (exi_136 I a))) (a) : WeightedIrreducibilityBounds V (F a) := by
  have := submodule_bound_of_compatible_valuations G.1 (prime_valuation_lt_one G)
  choose F' r using fun a => compatible_lift_iff_mem_range.1 (h a).1
  let t : Fin (T.n + 1) → ZeroFreePolydisc T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (weighted_bounds_iff_residue_zero (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [exi_136, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := coordinate_derivation_criterion p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, pderiv_map_1, (weighted_bounds_iff_residue_zero (pderiv _ _)).1 (by rw [← pderiv_map_1, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, weighted_bounds_iff_residue_zero]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((period_map_eq_of_normalized ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (eq_zero_of_pairing_vanishes G c)

variable (m V p) in
def FinitaryPlaceInvolution (Φ : InvariantTensorStabilizer T) (w : ValuationSubring T.Ω) : Prop := m.ValuationIntegralityCriterion V w ∧ m.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.ideal_tuple_condition d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.ideal_tuple_condition k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤
variable (p Φ) in
abbrev symplectic_similitude_restriction (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure DualLieFrames (Φ : InvariantTensorStabilizer T) (w : ValuationSubring T.Ω) : Prop where
  integral_and_residue_independent : m.ValuationIntegralityCriterion V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (symplectic_similitude_restriction p Φ i l)) < 1
variable (m V A w) in
def padic_operator_condition : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.ideal_tuple_condition j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem mem_pullback_iff : T.ι f ∈ bilinear_operation_bound Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (ext_apply_inclusion _ f))
theorem valuation_transform_lt_one_iff : (bilinear_operation_bound Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (ext_apply_inclusion _ f)))
theorem integrality_of_group_action (u : m.ValuationIntegralityCriterion V w) (a : γ ∈ m.Γ) : m.ValuationIntegralityCriterion V (bilinear_operation_bound (T.ρ γ) w) := u.exi_108 a
theorem similitude_restriction_mem_intersection (b : Int_100 s g Φ) (i l : m.κ) : T.ideal_tuple_condition (1 + p) (symplectic_similitude_restriction p Φ i l) ∧ symplectic_similitude_restriction p Φ i l ∈ T.exists_base_coordinates_of_galois_stable_line (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) :=
  have z := fun i => mem_span_of_mem_bounded (H := m.Γ) (A := m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) inf_le_left (m.mem_subgroup_space_of_mem_top i)
  ⟨total_degree_sub_le_3 (total_degree_mul_le_of_add_le ((ideal_tuple_map b).2 (m.map_zeta_ratio_inv_action i)) (ideal_tuple_pow l p)) (total_degree_mul_le_of_add_le ((ideal_tuple_map b).2 (m.map_zeta_ratio_inv_action l)) (ideal_tuple_pow i p)), (ThetaLevelHypotheses _).sub_mem
    ((ThetaLevelHypotheses _).mul_mem (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top i)) ((ThetaLevelHypotheses _).pow_mem (z l) p)) ((ThetaLevelHypotheses _).mul_mem (fixed_of_conjugate_fixed b (m.mem_subgroup_space_of_mem_top l)) ((ThetaLevelHypotheses _).pow_mem (z i) p))⟩
theorem mixed_monomial_reconstruction (u : m.ValuationIntegralityCriterion V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (projective_filtration_family m V i)).1
theorem exists_coordinate_valuation_one (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.exists_character_of_unit_valuation u
  exact (PadicComplexRealization.ultrametric_theta_torsion_criterion k).imp fun i => (PadicComplexRealization.monomial_valuation_one_iff T.ι w (mixed_monomial_reconstruction u) c).1 e i
theorem DualLieFrames.valuation_map_eq_one_1 (F : DualLieFrames m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (valuation_eq_one_of_mul_eq_one (F.mem l) (pow_mem (mixed_monomial_reconstruction F.integral_and_residue_independent i) p) (mab_100 (by simp [e, h]) this)).1
theorem DualLieFrames.image_mem_of_dual_frames (F : DualLieFrames m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.generated_subring_le (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.integral_and_residue_independent.algebraic_relation_of_cofinite_specializations c).2 a) F.mem
theorem DualLieFrames.section_of_specialization (ge : product_locus_dimension_bound_1) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (b : Int_100 s g Φ) (F : DualLieFrames m V p Φ w) : FinitaryPlaceInvolution m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.WittCoordinateLift V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.exists_bounded_eliminant_of_invariant_family
  obtain ⟨I, τ, c⟩ := (weighted_polynomial_degree T m V p G x).1 k
  replace weighted_polynomial_degree := (weighted_polynomial_degree T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.integral_and_residue_independent.exists_adjoin_coeffs_of_valuation_cover (a := projective_filtration_family m V _) fun h => (PadicComplexRealization.eval_specialization_eq_eval_1 k.1 h).ne (eq_zero_of_pairing_vanishes G c)
  have u1 := F.valuation_map_eq_one_1 u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have mem_subfield_of_algebraic_sequence : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := exists_ring_maps_with_nilpotent_images (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.ideal_tuple_condition j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (refinement_eq_mul_pow _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (is_unit_at_iff_valuation_eq_one.1 u1).1
    rw [← valuation_mul_of_left_eq_one u1, d 1 _ (m.map_zeta_ratio_inv_action i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have h_mem_2254 : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.generated_subring_le (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (algebra_map_mem_level_zero c)]; exact mul_mem (pow_mem (mem_of_valuation_eq_one mem_subfield_of_algebraic_sequence) 0) (F.image_mem_of_dual_frames _ (m.derivation_variable_mem_supported a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.map_zeta_ratio_inv_action i)]; exact mul_mem (pow_mem (mem_of_valuation_eq_one mem_subfield_of_algebraic_sequence) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have tendsto_inv_pow_at_top_zero : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => period_map_eq_of_normalized _
  have r1 : ∀ a a', r ψ h_mem_2254 a = r T.ι (fun a h => (F.integral_and_residue_independent ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (period_map_eq_of_normalized _))
  have sp : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.image_mem_of_dual_frames) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (tendsto_inv_pow_at_top_zero _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.integral_and_residue_independent.valuation_map_lt_one_iff_2 e).2 l)
  have gb : m.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) := fun a => ⟨mem_pullback_iff.2 (F.image_mem_of_dual_frames a a.2), valuation_transform_lt_one_iff.trans ((tendsto_inv_pow_at_top_zero _ F.image_mem_of_dual_frames a).symm.trans ⟨ge T m V p G _ _ (projective_filtration_family m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((bounded_power_series_subring V _).comap ((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.integral_and_residue_independent ⟨a, h⟩).1)).comap (r ψ h_mem_2254)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.generated_subring_le (fun e a => ⟨⟨_, m.derivation_variable_mem_supported a⟩, ⟨⟨_, m.derivation_variable_mem_supported a⟩, show τ (algebraMap _ _ e) ∈ bounded_power_series_subring V _ by
      rw [AlgHom.commutes]; exact constant_mem_bounded_series a, ((r1 _ _).2 (by simp [d 0 _ (algebra_map_mem_level_zero e)])).symm⟩, rfl⟩) fun i => ⟨projective_filtration_family m V i, ⟨projective_filtration_family m V i ^ p,
        show τ (m.z i ^ p) ∈ bounded_power_series_subring V _ by rw [map_pow]; exact prime_pow_mem_bounded_series (prime_valuation_lt_one G) (weighted_polynomial_degree (projective_filtration_family m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.integral_and_residue_independent, gb, _, exi_136 I, balancing_mem_and_ideal_condition, fun j a h e i => (gb _).2.1 (valuation_transform_lt_one_iff.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ bounded_power_series_subring V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have triple_sub_one_mul_eq_zero : w.valuation (ν ^ j) = 1 := by simp [mem_subfield_of_algebraic_sequence]
    have := weighted_bounds_of_independent_sum G c _ a1 (by
      have := (weighted_polynomial_degree _).2.2 ((F.integral_and_residue_independent (∑ i, a' i * ⟨_, (balancing_mem_and_ideal_condition (I := I) i).1⟩)).2.1 (by
        rw [← valuation_mul_of_left_eq_one triple_sub_one_mul_eq_zero] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.integral_and_residue_independent ⟨_, (balancing_mem_and_ideal_condition (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← valuation_mul_of_left_eq_one triple_sub_one_mul_eq_zero, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.integral_and_residue_independent _).2.2 ((weighted_polynomial_degree _).2.1 this))
  have := Fact.mk G.1
  have := submodule_bound_of_compatible_valuations G.1 (show w.valuation p < 1 by simpa using (F.integral_and_residue_independent.valuation_map_lt_one_iff_2 p).2 (by simpa using prime_valuation_lt_one G))
  have := submodule_bound_of_compatible_valuations G.1 (prime_valuation_lt_one G)
  set a := MvPolynomial.aeval (projective_filtration_family m V ∘ I) P with ha
  have e : r ψ h_mem_2254 a = 0 := (tendsto_inv_pow_at_top_zero _ _ a).2 (valuation_lt_one_of_coefficients ψ fun k => by
    rw [d k _ (recursive_coeff_mem_1 _ k), ← coeff_map_realization b]
    exact homogeneous_system_change_of_basis (pow_mem (mem_of_valuation_eq_one mem_subfield_of_algebraic_sequence) k) (coefficient_valuation_lt_one (f := Φ a.1) G F.integral_and_residue_independent (fun k => by rw [coeff_map_realization b]; exact F.image_mem_of_dual_frames _ (m.weight_coefficient_mem_algebra a.2 k)) ((tendsto_inv_pow_at_top_zero _ F.image_mem_of_dual_frames a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ h_mem_2254).comp (MvPolynomial.aeval (projective_filtration_family m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.integral_and_residue_independent ⟨a, h⟩).1).comp (MvPolynomial.aeval (projective_filtration_family m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (projective_filtration_family m V (I i)) (projective_filtration_family m V (I i) ^ p)).2 (z _)) P
  have := (weighted_polynomial_degree a).2.2 ((F.integral_and_residue_independent a).2.1 ((tendsto_inv_pow_at_top_zero T.ι (fun a h => (F.integral_and_residue_independent ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine prime_dvd_coeff_of_translate_zero G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((weighted_bounds_iff_residue_zero (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (projective_filtration_family m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [projective_filtration_family] using c.2.2.2 i) P ▸ this

end finite_scale_index.analytic_index_list_1
