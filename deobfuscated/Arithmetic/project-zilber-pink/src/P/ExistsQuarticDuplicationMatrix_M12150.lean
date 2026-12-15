import P.EvalAndPolyNeZeroOfValuationOne_M15888
import P.ContDiffAtSmulFderivApply_M81209

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 IsLocalRing Matrix
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem adjoint_bound_mono (h : PolynomialGrowthFiltration K L N) (l : N ≤ N') : PolynomialGrowthFiltration K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem total_degree_map_le_2 (h : PolynomialGrowthFiltration K L N) : PolynomialGrowthFiltration (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem comap_valuation_le_iff_2 (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem measure_regular_map {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : measure_regular_on K L (w.comap e.toRingHom) p π t) :
    measure_regular_on (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (comap_valuation_le_iff_2 e _ _).1 (a y k ((dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ _).2 (by simpa using l))
theorem local_ideal_condition_map {π : Ω} (h : satisfies_local_ideal_condition K (w.comap e.toRingHom) π) : satisfies_local_ideal_condition (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (comap_valuation_le_iff_2 e _ _).1 (h.2.2.2.1 y k ((dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem definable_matrix_mul_eq_one {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (valuation_eval_var_lt_one x n) y).ne h, by_contra fun n => (small (valuation_eval_var_lt_one y n) x).ne (mul_comm a b ▸ h)⟩
theorem cancel_nonzero_differentiable_factor {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (is_unit_at_iff_valuation_eq_one.1 x).1 b ▸ mul_mem (is_unit_at_iff_valuation_eq_one.1 x).2.2 h
def linear_coeff_derivation {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem derivation_eq_linear_coeff {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : linear_coeff_derivation Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[Alg_100] T.R} {P Q : IntermediateField ℚ ℂ → Alg_100 → Prop} {f : T.R}
theorem rational_family_bounds_mono (h : RationalMatrixFamilyBounds V P) (k : ∀ K π, P K π → Q K π) : RationalMatrixFamilyBounds V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem rational_matrix_family_bounds_and (h : RationalMatrixFamilyBounds V P) (k : RationalMatrixFamilyBounds V Q) : RationalMatrixFamilyBounds V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem exists_uniform_exponent_for_matrix_coefficients (G : PairedRepresentationBounds m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.derivation_of_leibniz_1.1
abbrev ex (Φ : T.R ≃ₐ[Alg_100] T.R) := T.ext Φ.toRingEquiv
theorem extension_apply_inclusion (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := ext_apply_inclusion _ f
theorem extension_fixes_common_zero (a : Alg_100) : ex Φ (common_zero_iff_of_span_eq T a) = common_zero_iff_of_span_eq T a := (extension_apply_inclusion _).trans (congrArg _ (Φ.commutes a))
theorem mem_pullback_iff : T.ι f ∈ bilinear_operation_bound Φ w ↔ T.ι (Φ f) ∈ w := extension_apply_inclusion (Φ := Φ) f ▸ Iff.rfl
theorem valuation_transform_lt_one_iff : (bilinear_operation_bound Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := extension_apply_inclusion (Φ := Φ) f ▸ dist_le_of_observable_family_close.T.comap_valuation_lt_one_iff_3 w _ _
theorem symm_transport_transport : bilinear_operation_bound Φ.symm (bilinear_operation_bound Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (extension_apply_inclusion f)).trans ((extension_apply_inclusion _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem map_polynomial_lift (K) (u : Set T.R) : (AffineLieMorphism T K u).map (ex Φ).toRingHom = AffineLieMorphism T K (Φ '' u) := by
  rw [AffineLieMorphism, AffineLieMorphism, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => extension_apply_inclusion f))
  rintro _ ⟨a, -, rfl⟩
  exact extension_fixes_common_zero a
theorem image_mem_affine_lie {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ AffineLieMorphism T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem integral_realization_inv (h : Int_100 s g Φ) : Int_100 s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.adjoint_commutator_estimate, smul_inv_smul, smul_inv_smul]
theorem mem_realization_of_norm_le_one : Int_100 1 (1 : T.G) .refl := fun x f => by simp
theorem fixed_of_conjugate_fixed (h : Int_100 s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line m'.Γ) : T.ρ γ (Φ f) = Φ f := eq_of_agree_on_eigenvectors fun x => by
  rw [eval_action, h, h, ← T.eval_smul_transform (g * γ * g⁻¹), a _ k, T.adjoint_commutator_estimate, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem comap_conj_mem_open (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem valuation_eval_lt_one_2 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := dist_le_of_observable_family_close.T.exists_balanced_affine_rescaling ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.eval_mem_of_generators_mem_1 h a a.2
  have : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem eval_smul_coordinate (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.map_zeta_ratio_inv_action i s x).trans (by rw [pow_one])
theorem exists_coordinate_valuation_one_1 {x : T.X} (h : m.WittCoordinateLift V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.common_positive_degree.1.ne ((map_zero _).symm.trans (m.common_positive_degree.2 _ hc)))
  rw [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (definable_matrix_mul_eq_one (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem exists_minor_of_unit_valuation (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (transfer_derivation_bounds m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.exists_bounded_eliminant_of_invariant_family
  exact ⟨c, hc, (exists_chart_for_parameter_fiber G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.exists_adjoin_coeffs_of_valuation_cover (a := ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩) fun n => (valuation_eval_lt_one_2 h n).ne k)⟩
theorem valuation_one_of_integrality_criterion (u : m.ValuationIntegralityCriterion V w) {a : Alg_100} (h : V.valuation a.1 = 1) : w.valuation (common_zero_iff_of_span_eq T a) = 1 :=
  (diagonal_exponent_le_add_one ((u.algebraic_relation_of_cofinite_specializations a).2 (is_unit_at_iff_valuation_eq_one.1 h).2.1)).eq_of_not_lt (mt (u.valuation_map_lt_one_iff_2 a).1 h.not_lt)

theorem midpoint_distance_sq_le : common_zero_iff_of_span_eq T 0 = 0 := by simp only [common_zero_iff_of_span_eq, map_zero]
theorem image_mem_period_growth_bounds : common_zero_iff_of_span_eq T 1 = 1 := by simp only [common_zero_iff_of_span_eq, map_one]
theorem coefficient_ratio_formula (G : PairedRepresentationBounds m V p) (u : m.ValuationIntegralityCriterion V w) : w.valuation p < 1 := by simpa using (u.valuation_map_lt_one_iff_2 p).2 (by simpa using exists_uniform_exponent_for_matrix_coefficients G)
theorem valuation_comparison_of_representation (ge : product_locus_dimension_bound_1) (G : PairedRepresentationBounds m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : FiniteRelationWitnesses m)
    (c : ∀ a (b : Alg_100), V.valuation b.1 < 1 → a.1 = algebraMap Alg_100 T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (projective_filtration_family m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => period_map_eq_of_normalized _
  have sp : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (projective_filtration_family m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (projective_filtration_family m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem exists_quartic_duplication_matrix (ge : product_locus_dimension_bound_1) (ja : polynomial_boundedness) (le : multivariate_polynomial_condition_14) (can : T.measure_compatibility) (G : PairedRepresentationBounds m V p) (G' : PairedRepresentationBounds m' V p) (cp : m.theta_family_condition V) (l : reindex_sigma_of_admissible m' m g ≤ p + 1)
    (b : Int_100 s g Φ) {a : Alg_100} (ha : a.1 = s.1) (u : m'.ValuationIntegralityCriterion V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (common_zero_iff_of_span_eq T a * d ^ T.k) = 1 ∧ RationalMatrixFamilyBounds V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) ∧ measure_regular_on (AffineLieMorphism T K (.range m'.z))
        (AffineLieMorphism T K (.range m'.z ∪ adjoint_conjugate_bracket_coordinates m Φ)) w p (common_zero_iff_of_span_eq T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := exists_minor_of_unit_valuation G' u
  obtain ⟨Θ, θ⟩ := exists_rational_intertwiner_of_weight_vanishing T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.generated_subring_le (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.algebraic_relation_of_cofinite_specializations c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (exists_chart_for_parameter_fiber G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (exists_chart_for_parameter_fiber G ψ hψ).1 c hc k
  have j : ∀ {m : T.PadicComplexRealization} (G : PairedRepresentationBounds m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, transfer_derivation_mem G c I⟩) = 1 →
      w.valuation (ψ ⟨_, relation_mem_top_algebra G I⟩) = 1 := fun {m} G ψ c I h e => (definable_matrix_mul_eq_one (h (⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ * projective_filtration_family m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can mem_realization_of_norm_le_one b rfl ha I' I (linear_coeff_derivation Θ θ.c0) (Matrix.ext fun i j => by
    simp [derivation_eq_linear_coeff, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [image_mem_period_growth_bounds, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[Alg_100] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have adjoin_bound_of_polynomial_relation : ∀ i (a : m'.A V ⊤), linear_coeff_derivation Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact cancel_nonzero_differentiable_factor (a := T.ι (transfer_derivation_bounds m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [derivation_eq_linear_coeff, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, rational_family_bounds_mono (le.2 T m' V p G' _ (comap_conj_mem_open (m' := m) g) (adjoint_conjugate_bracket_coordinates m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_conjugate_fixed b q (m.mem_subgroup_space_of_mem_top i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := abs_val_form_le T.Ω _ _ w _ p G.1 (adjoint_bound_mono d l) (q w u).1 (coefficient_ratio_formula G' u) _ (linear_coeff_derivation Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [derivation_eq_linear_coeff, θ.cs, coeff_C], image_mem_affine_lie (.inr ⟨I i, rfl⟩), h1 _, fun y mixed_anticommutator_eq_scaled_delta y2 => by
      obtain ⟨a, b, evr_100, blm_100⟩ := (q w u).2 y mixed_anticommutator_eq_scaled_delta y2
      have := adjoin_bound_of_polynomial_relation i a
      rw [← blm_100, Derivation.leibniz] at this
      exact cancel_nonzero_differentiable_factor (u.exists_adjoin_coeffs_of_valuation_cover evr_100) (by simpa using sub_mem this (mul_mem y2 (adjoin_bound_of_polynomial_relation i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, add_le_mul_add_div⟩, mul_pow_add_sq_le⟩ := H' e
  exact ⟨fun a => ⟨mem_pullback_iff.2 (hψ a), valuation_transform_lt_one_iff.trans (valuation_comparison_of_representation ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.valuation_map_lt_one_iff_2 c).2 l) mul_pow_add_sq_le a)⟩, r1, r2, I b, add_le_mul_add_div⟩

theorem section_of_specialization (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (integral_field_realization_norm_of_coords : weighted_residue_transform) (ge : product_locus_dimension_bound_1) (ja : polynomial_boundedness) (le : multivariate_polynomial_condition_14) : graded_family_bound_of_height_growth := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := integral_realization_inv b
  have exists_separating_vanishing_polynomial : ∀ {P}, RationalMatrixFamilyBounds V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (exists_uniform_exponent_for_matrix_coefficients G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have sum_mul_map_sub_sum : ∀ {w}, m'.ValuationIntegralityCriterion V w → ∀ (c : Alg_100) d, w.valuation (common_zero_iff_of_span_eq T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (common_zero_iff_of_span_eq T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := valuation_one_of_integrality_criterion u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [common_zero_iff_of_span_eq, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((integral_field_realization_norm_of_coords T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (integral_field_realization_norm_of_coords T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [midpoint_distance_sq_le]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (transfer_invariant_valuation_predicate T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : common_zero_iff_of_span_eq T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap Alg_100 T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / common_zero_iff_of_span_eq T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (eq_of_agree_on_eigenvectors fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, eval_smul_coordinate, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := exists_quartic_duplication_matrix ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ exists_monic_division_degree_bound ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := exists_separating_vanishing_polynomial d2
    exact (sum_mul_map_sub_sum u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := exists_quartic_duplication_matrix ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (diagonal_exponent_le_add_one (u.int (int i))).eq_of_not_lt (by rw [valuation_transform_lt_one_iff, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((sum_mul_map_sub_sum u 1 d d1).symm.trans (by rw [image_mem_period_growth_bounds, map_one]))
    refine ⟨(exists_separating_vanishing_polynomial d2).elim fun _ ⟨_, a⟩ => symm_transport_transport (Φ := Φ) (w := w) ▸ (a.2 d3).1, rational_family_bounds_mono d2 fun K π a => ?_⟩
    have := measure_regular_map (ex Φ) (a.2 d3).2
    simp only [map_polynomial_lift, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, extension_apply_inclusion, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := exists_coordinate_valuation_one_1 h.1
  obtain ⟨N, hN⟩ := ((integral_field_realization_norm_of_coords T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.mem_valuation_subring_of_is_integral (T.ev (s • g • x) : T.R →+* ℂ) V (m'.eval_mem_of_generators_mem_1 h.2.1) (((integral_field_realization_norm_of_coords T m' V p G').2.1
    (algebraMap Alg_100 T.R (p : Alg_100)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine exists_monic_division_degree_bound ((map_pow _ _ N).trans_le (hN w u (valuation_eval_var_lt_one (u.int (int i)) fun e => H ⟨bilinear_operation_bound Φ.symm w, ?_, i, ?_⟩)))
      · exact (symm_transport_transport (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (diagonal_exponent_le_add_one (mem_pullback_iff.2 (u.int (int i)))).eq_of_not_lt (mt valuation_transform_lt_one_iff.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (exists_uniform_exponent_for_matrix_coefficients G)

end finite_scale_index.IntegralValuations.P
