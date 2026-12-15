import P.PolynomialExpressionBoundMapOfMonomial_M47081
import P.FgAdjoinAndIsTranscendenceBasis_M94398

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntegralLinearAlgebra
open finite_scale_index finite_scale_index.L Matrix Finset PolynomialMethods.AckermannBounds_1
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation)
section
open Complex finite_scale_index.Lie
theorem exists_vector_pair_of_map : integral_multivariate_polynomial_condition_2 := by
  rintro n m L L' α J J' E r A U P h blo_104 ne _ rfl
  have b : ∀ x y, exists_integral_commutator_expansion L' ℂ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ x) (minpoly_eq_of_monic_irreducible ℂ α *ᵥ y) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ exists_integral_commutator_expansion L ℂ x y := fun x y => ((rectangular_matrix_condition.derivation_valuation_bound_mono ℂ h).exists_integral_commutator_expansion x y).symm
  have j : ∀ y, exists_integral_commutator_expansion L' ℂ (block_mem_lie_algebra_iff J') (minpoly_eq_of_monic_irreducible ℂ α *ᵥ y) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ exists_integral_commutator_expansion L ℂ (block_mem_lie_algebra_iff J) y := fun y => by
    have q : minpoly_eq_of_monic_irreducible ℂ α = (exists_positive_trace_ratio α).map ofRealHom := Matrix.ext fun _ _ => by simp [minpoly_eq_of_monic_irreducible, exists_positive_trace_ratio]
    have := congrArg (fun M => M.map ofRealHom) blo_104
    simp only [Matrix.map_mul, ← q] at this
    rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, ad_complexification, ad_complexification]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : complex_coordinate_condition n ℂ, (∀ k, v k ∈ E) → ∀ k, (minpoly_eq_of_monic_irreducible ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (minpoly_eq_of_monic_irreducible ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => minpoly_eq_of_monic_irreducible ℂ α *ᵥ P.e i, fun i => minpoly_eq_of_monic_irreducible ℂ α *ᵥ P.f i, P.c, P.μ, P.operator_relations_of_anticommutation, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [optional_place_transition, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [exists_combined_theta_data, j, P.con_105, mulVec_smul]
  · rw [b, b, exists_combined_theta_data, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (span_scalar_tower (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (exists_combined_theta_data σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (exists_combined_theta_data σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [exists_combined_theta_data, b]
    exact P.eval_eq_zero_of_mapped_theta_vanishing _ (c W a) u σ k l
  · simp only [exists_combined_theta_data, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem exi_111 {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem homogeneous_relations_change_basis (D : IsHypersurfacePresentation) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : IntegralLieBracket m) (p : _), IsHypersurfacePresentation.OrderedFamilyIso ⟨m, L, exists_positive_trace_ratio β' *ᵥ D.y₀, p⟩ D β ∧ D.OrderedFamilyIso ⟨m, L, _, p⟩ β' ∧ aeval_eq_zero_iff_of_prime_relation β (exists_positive_trace_ratio β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.WeightedIrreducibilityBounds L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : complex_coordinate_condition m ℚ →ₗ[ℚ] transform_compatible m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, ad_add_3, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : complex_coordinate_condition m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : IntegralLieBracket m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, ad_mul_vec_eq_neg_swap, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, ad_mul_vec_eq_commutator, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.WeightedIrreducibilityBounds D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.WeightedIrreducibilityBounds L D.L β' β := ⟨a, fun x => by rw [s, u], s1.lie_hom_of_commutator⟩
  have e : exists_positive_trace_ratio β *ᵥ exists_positive_trace_ratio β' *ᵥ D.y₀ = D.y₀ := (s2.derivation_valuation_bound_mono ℝ).wei_100 _
  have d := (exi_111 b).2.antisymm (exi_111 a).2
  have q := (s1.derivation_valuation_bound_mono ℝ).field_range_le_of_ratios_generate D.mem
  exact ⟨L, q, ⟨(exi_111 b).1, d, Top.U.WeightedIrreducibilityBounds.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(exi_111 a).1, d.symm, Top.U.WeightedIrreducibilityBounds.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem pairing_condition_of_abs_det_le {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : is_dependent_over_set R x) : |z| ≤ R := abs_le_of_dependence (dependent_of_injective_map (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem eval_two_relation_of_algebraic_coefficients (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) (c : n ≤ R)
include l b c
theorem co {J : complex_coordinate_condition n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, valuation_tuple_equivalent R (J (Pi.single a 1))) {x} (s : valuation_tuple_equivalent R (J x)) : valuation_tuple_equivalent (F R) x := by
  have e : ∀ x : complex_coordinate_condition n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (eval_two_relation_of_algebraic_coefficients c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem paired_splitting_comparison {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : WeightedIrreducibilityBounds R M) {x} (s : valuation_tuple_equivalent R (M *ᵥ x)) : valuation_tuple_equivalent (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (eval_two_relation_of_algebraic_coefficients c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem valuation_equivalent_of_ad_irreducible {L : IntegralLieBracket n} (s : EvenHeightInequalities R L) {J} (p : J ∈ homogeneous_system_of_integral_extension L) {w} (h : WeightedIrreducibilityBounds R (ad L ℂ w)) : valuation_tuple_equivalent (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact paired_splitting_comparison l s.1 s.2.1 (fun x y q => ad_injective_1 p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => exists_int_eq_coordinate (s.2.2 _ _ _) (blm_100 s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : domain_vector_condition F G) (bs : field_valuation_condition_2 F) : siegel_family_number_field_valuation_condition G := by
  intro D R k N j v b hk hN weighted_polynomial_degree exists_integral_commutator_expansion sp cont_diff_at_smul_fderiv_apply Λ
  have g := h.1
  let J : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have h_loc_25182 : Function.Injective J := fun x y e => weighted_polynomial_degree (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, bilinear_mem_shifted_stage⟩ := bs (F R) _ (J '' Set.range v) (definable_vector_combination g b) ((Fintype.card_prod _ _).trans_le ((mat_101 (eval_two_relation_of_algebraic_coefficients hk) (eval_two_relation_of_algebraic_coefficients hk)).trans
    (graded_fraction_bound_2 g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact is_dependent_over_set_mono_1 (cont_diff_at_smul_fderiv_apply a _ _) (diagonal_exponent_le_add_one g R))
  have lambda_eq_neg_smul_inverse : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 mem_subfield_of_algebraic_sequence using fun i => lambda_eq_neg_smul_inverse.le (B i).2
  have h_exists_141 : ∀ x ∈ Λ, ∃ z : complex_coordinate_condition m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, lambda_eq_neg_smul_inverse.ge ⟨x, p, rfl⟩⟩, h_loc_25182 (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, lambda_eq_neg_smul_inverse.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (mem_subfield_of_algebraic_sequence i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext mem_subfield_of_algebraic_sequence : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (h_exists_141 x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, WeightedIrreducibilityBounds (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, WeightedIrreducibilityBounds (F (F (F^[t] R))) (j x) → valuation_tuple_equivalent (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', valuation_tuple_equivalent (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := contains_special_linear_iterate g b t
    have w := (diagonal_exponent_le_add_one g (F^[t] R)).trans (diagonal_exponent_le_add_one g _)
    have kt := eval_two_relation_of_algebraic_coefficients (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (definable_vector_combination g (definable_vector_combination g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (h_loc_25182.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => is_dependent_over_set_mono_1 (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [exists_integral_commutator_expansion]; exact dependence_sub g (definable_vector_combination g c) (weighted_bounds_mul g c kt (s i) (s i') p p') (weighted_bounds_mul g c kt (s i') (s i) p p')
  have s0 : ∀ i, WeightedIrreducibilityBounds (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (is_dependent_over_set _) (congrFun (mem_subfield_of_algebraic_sequence i) (p, q))).mpr (bilinear_mem_shifted_stage i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, blm_100 (contains_special_linear_iterate g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := h_exists_141 _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (is_unit_factorial_of_le_1 _).trans (graded_fraction_bound_2 (F := F) g (contains_special_linear_iterate g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (dependent_map (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have analytic_complexity_bound : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ analytic_complexity_bound, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ analytic_complexity_bound, a']
  have s1 : ∀ i, WeightedIrreducibilityBounds (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact is_dependent_over_set_mul (F := F) g (contains_special_linear_iterate g b 6) (exists_int_eq_coordinate ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (blm_100 (contains_special_linear_iterate g b 6))) (is_dependent_over_set_mono_1 (s0 i p q) (up g R 2 6))
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, ist_101, ite_101, y, -, hc⟩ := homogeneous_relations_change_basis D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, ad_smul_of_comm_ring, mulVec_smul, inv_smul_smul₀ analytic_complexity_bound, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ analytic_complexity_bound,
      mul_inv_cancel_left₀ analytic_complexity_bound] using d2 i k i'
  refine ⟨_, _, _, ist_101, ite_101, a1, y, EvenHeightInequalities.mono (h.valuation_le_aeval_pow R 10) ⟨contains_special_linear_iterate g b _, hm.trans (up g R 2 10), fun i k i' => pairing_condition_of_abs_det_le (hc i k i') (mul_106 i i' k)⟩,
    fun x q => (shifted_commutator_sandwich_eq_zero x (q.mono (up g R 0 9))).mono (h.valuation_le_aeval_pow R 10), fun i => (s1 i).mono (h.valuation_le_aeval_pow R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨h_exists_141 x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end PolynomialMethods.prime_finset_condition_6.IntegralLinearAlgebra
