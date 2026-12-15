import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.AlgebraicRelationOfCofiniteSpecializat_M94056
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.SeparatingLiftFamily
open CategoryTheory AlgebraicGeometry int_106 Additive
open w_arith.AbelianHeights_1 (AbelianVariety_1)
open w_arith.AbelianHeights_1.AbelianVariety_1 (sectionValue_1)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem section_value_eq_evaluation (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue_1 P U s = ev P h s := by
  unfold sectionValue_1
  rw [dif_pos h, gamma_spec_app_eq_eval]
theorem section_value_eq_zero_of_not_mem (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue_1 P U s = 0 := by
  unfold sectionValue_1
  rw [dif_neg h]
theorem section_value_spec_map_comp (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue_1 (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (sectionValue_1 P U s) := by
  rw [section_value_eq_evaluation _ ((variable_pow_eq_sum_iff_map P ψ).2 h), section_value_eq_evaluation _ h, eval_frobenius_scaling P ψ h]
theorem section_value_ne_zero_iff (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue_1 P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [section_value_eq_evaluation P h]
  exact eventually_ne_of_injective_fderiv P h s
theorem section_relation_of_base_change (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, sectionValue_1 P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := algebraic_relation_of_cofinite_specializations π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← eventually_ne_of_injective_fderiv P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, section_value_eq_evaluation P h]
end
variable {K : Ground_1} {A : AbelianVariety_1 K} {m : ℕ} (c : ProjectiveCoordinateCover A m) {R : Type} [Field R] {e : K →+* R}
def sum_mul_map_sub_sum (P : A.poi_100 e) (j : Fin m) : Fin m → R := fun i => sectionValue_1 (toMul P).left _ (c.s j i)
theorem tendsto_of_flat_valuation_transfer {P : A.poi_100 e} {j : Fin m} (h : point_lies_in_open P (c.U j)) : sum_mul_map_sub_sum c P j j = 1 := by
  unfold sum_mul_map_sub_sum
  rw [c.self, section_value_eq_evaluation _ h, map_one]
theorem exists_bounded_integral_realization {P : A.poi_100 e} {i j : Fin m} (h : point_lies_in_open P (c.U i)) (h' : point_lies_in_open P (c.U j)) : ∃ a : R, a ≠ 0 ∧ sum_mul_map_sub_sum c P j = a • sum_mul_map_sub_sum c P i :=
  ⟨sum_mul_map_sub_sum c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (tendsto_of_flat_valuation_transfer c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem mem_open_of_transition_ne_zero {P : A.poi_100 e} {i j : Fin m} (h : point_lies_in_open P (c.U j)) (n : sum_mul_map_sub_sum c P j i ≠ 0) : point_lies_in_open P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((section_value_ne_zero_iff (toMul P).left h (c.s j i)).1 n)
theorem germ_submodule_of_spanning (P : cartier_image_condition A) (U : A.toOver.left.Opens) : point_lies_in_open (A := A) (i := algebraMap K Q) (up A P) U ↔ point_lies_in_open P U := variable_pow_eq_sum_iff_map (toMul P).left (algebraMap K Q)
theorem cartier_evaluation_on_open {P : cartier_image_condition A} {j : Fin m} (h : point_lies_in_open P (c.U j)) : sum_mul_map_sub_sum (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ sum_mul_map_sub_sum c P j :=
  funext fun i => section_value_spec_map_comp (toMul P).left (algebraMap K Q) h (c.s j i)
theorem smul_mem_subring_matrix (s : compatible_group_actions K) (P : TranslatedThresholdFamily A) (U : A.toOver.left.Opens) : point_lies_in_open (A := A) (i := algebraMap K Q) (s • P : TranslatedThresholdFamily A) U ↔ point_lies_in_open (A := A) (i := algebraMap K Q) P U :=
  variable_pow_eq_sum_iff_map P.derivation_compatibility_of_realizations (s.1 : Q →+* Q)
theorem translated_point_chart_condition (s : compatible_group_actions K) {P : TranslatedThresholdFamily A} {j : Fin m} (h : point_lies_in_open (A := A) (i := algebraMap K Q) P (c.U j)) :
    sum_mul_map_sub_sum (e := algebraMap K Q) c (s • P : TranslatedThresholdFamily A) j = s.1 ∘ sum_mul_map_sub_sum (e := algebraMap K Q) c P j :=
  funext fun i => section_value_spec_map_comp P.derivation_compatibility_of_realizations (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.poi_100 e} {i j : Fin m} (h : point_lies_in_open P (c.U i)) (h' : point_lies_in_open P' (c.U j)) {a : R} (q : sum_mul_map_sub_sum c P i = a • sum_mul_map_sub_sum c P' j) : P = P' := by
  have u := mem_open_of_transition_ne_zero c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (tendsto_of_flat_valuation_transfer c h)))
  obtain ⟨b, -, r⟩ := exists_bounded_integral_realization c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, tendsto_of_flat_valuation_transfer c h, tendsto_of_flat_valuation_transfer c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem gram_form_eq_quadratic_of_sum (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.poi_100 e), point_lies_in_open P (c.U j) →
    (∑ w, e (p w) * ∏ s, sum_mul_map_sub_sum c P j (w s) ≠ 0 ↔ point_lies_in_open P O) := by
  obtain ⟨O, l, h⟩ := section_relation_of_base_change A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end CanonicalHeights_1.P.SeparatingLiftFamily

open CanonicalHeights_1.P.SeparatingLiftFamily in
theorem CanonicalHeights_1.P.scalar_tower_polynomial_comparison (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) : CanonicalHeights_1.dedekind_number_field_condition_21 := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : TranslatedThresholdFamily A => local_orbit_comparison P.derivation_compatibility_of_realizations c.cover
    exact ⟨fun P => sum_mul_map_sub_sum (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, point_lies_in_open P (c.U j) := local_orbit_comparison (Additive.toMul P).left c.cover
    have h' : point_lies_in_open P' (c.U j) := (germ_submodule_of_spanning P' _).1 ((congrArg (fun Z : TranslatedThresholdFamily A => point_lies_in_open (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((germ_submodule_of_spanning P _).2 h))
    have := (cartier_evaluation_on_open c h).symm.trans ((congrArg (fun Z : TranslatedThresholdFamily A => sum_mul_map_sub_sum (e := algebraMap K Q) c Z j) q).trans (cartier_evaluation_on_open c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : TranslatedThresholdFamily A, ∃ j, point_lies_in_open (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = sum_mul_map_sub_sum (e := algebraMap K Q) c P j := hy
  choose j exists_uniform_theta_exponent period_pairing_sequence using hy
  refine ⟨fun P z => one_ne_zero ((SeparatingLiftFamily.tendsto_of_flat_valuation_transfer c (exists_uniform_theta_exponent P)).symm.trans (congrFun ((period_pairing_sequence P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (exists_uniform_theta_exponent P) (exists_uniform_theta_exponent P') ((period_pairing_sequence P).symm.trans (q.trans (congrArg (a • ·) (period_pairing_sequence P'))))
  · obtain ⟨a, a0, q⟩ := exists_bounded_integral_realization c ((smul_mem_subring_matrix s P _).2 (exists_uniform_theta_exponent P)) (exists_uniform_theta_exponent (s • P))
    exact ⟨a, a0, (period_pairing_sequence _).trans (q.trans (congrArg (a • ·) ((translated_point_chart_condition c s (exists_uniform_theta_exponent P)).trans (congrArg (s.1 ∘ ·) (period_pairing_sequence P).symm))))⟩
  · have h := (germ_submodule_of_spanning P _).1 (exists_uniform_theta_exponent (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ sum_mul_map_sub_sum c P (j (up A P)) := (period_pairing_sequence _).trans (cartier_evaluation_on_open c h)
    have e2 := ana_100 (sum_mul_map_sub_sum c P) (j (up A P)) fun i => (em (point_lies_in_open P (c.U i))).elim (fun u => .inr (exists_bounded_integral_realization c h u))
      fun u => .inl (funext fun k => section_value_eq_zero_of_not_mem (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold ProjectiveCoordinateCover.height_1 sum_mul_map_sub_sum
    first | rfl | congr!
  · refine commuting_nilpotent_derivation_reduction (K := K) p _ fun φ => by_contra fun z => ?_
    rw [period_pairing_sequence] at z
    obtain ⟨O, l, hO⟩ := gram_form_eq_quadratic_of_sum c (j P) fun w => φ (p w)
    obtain ⟨a, subring_mem_of_generators, distinguished_submodule⟩ := hS O (nonempty_blowup_comparison P.derivation_compatibility_of_realizations ((hO Q (algebraMap K Q) P (exists_uniform_theta_exponent P)).1 z))
    have eval_tensor_polynomial : point_lies_in_open a (c.U (j P)) := mono (Additive.toMul a).left l distinguished_submodule
    obtain ⟨t, t0, q⟩ := exists_bounded_integral_realization c ((germ_submodule_of_spanning a _).2 eval_tensor_polynomial) (exists_uniform_theta_exponent (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ sum_mul_map_sub_sum c a (j P)) := (period_pairing_sequence _).trans (q.trans (congrArg (t • ·) (cartier_evaluation_on_open c eval_tensor_polynomial)))
    have := h _ ⟨a, subring_mem_of_generators, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a eval_tensor_polynomial).2 distinguished_submodule (weighted_sum_on_count_fibre p t0 this φ)
