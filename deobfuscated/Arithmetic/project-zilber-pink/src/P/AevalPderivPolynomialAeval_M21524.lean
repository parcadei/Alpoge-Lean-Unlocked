import P.AevalPreservesCongruence_M85744
import P.BoundedProductRing_M07024

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra MvPowerSeries IsLocalRing
open scoped Classical
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {y : T.X} {p : ℕ} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
  {φ : κ →+* κ} {Φ : InvariantTensorStabilizer T} {t t' : m.A V ⊤ →+* ZeroFreePolydisc T (triple_iterate_le_of_ack_bound V)}

variable (m) in
def bounded_weighted_family_estimate (w : integer_index V) : m.A V ⊤ := ⟨_, m.derivation_variable_mem_supported (c := w.1) w.2⟩
theorem mem_adjoin_iff_exists_preimage {Ω : Type} [CommRing Ω] [Algebra (triple_iterate_le_of_ack_bound V) Ω] (β : m.A V ⊤ →+* Ω) (h : ∀ w, β (bounded_weighted_family_estimate m w) = algebraMap _ Ω (residue _ w)) (c : Ω) :
    c ∈ Algebra.adjoin (triple_iterate_le_of_ack_bound V) (.range fun i => β (projective_filtration_family m V i)) ↔ ∃ a, β a = c := by
  refine ⟨fun q => Algebra.adjoin_le (S := ⟨β.range.toSubsemiring, fun r => (residue_surjective r).elim fun w e =>
    ⟨_, (h w).trans (congrArg _ e)⟩⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) q, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨b, q, e⟩ := m.generated_subring_le (S := ((Algebra.adjoin (triple_iterate_le_of_ack_bound V) (.range fun i => β (projective_filtration_family m V i))).toSubring.comap β).map (m.A V ⊤).subtype)
    (fun c o => ⟨bounded_weighted_family_estimate m ⟨c, o⟩, show β _ ∈ Algebra.adjoin _ _ from (h _).symm ▸ Subalgebra.algebraMap_mem _ _, rfl⟩)
    (fun i => ⟨projective_filtration_family m V i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ q
variable (τ r φ Φ t t') in
structure LieDirectSumDecomposition : Prop where
  co : ∀ a μ, coeff μ (t a) = dist_le_of_rare_residue_error V (coeff μ (τ a.1)) ∧ coeff μ (t' a) = dist_le_of_rare_residue_error V (coeff μ (τ (Φ a.1)))
  mem_of_compatible_ring_lift : ∀ a : m.A V ⊤, τ a.1 ∈ hypersurface_rank_condition V _ ∧ τ (Φ a.1) ∈ hypersurface_rank_condition V _
  ker : ∀ a, r a = 0 ↔ t a = 0
  rel : ∀ a b c d, φ (r a) * r b = φ (r c) * r d ↔ t' a * t b = t' c * t d
  int : ∀ a, IsIntegral (m.A V ⊤) (Φ.symm a.1) → (φ.comp r).IsIntegralElem (r a)
theorem van_200 (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (residue_approximation_of_discrete_norm : valued_extension_condition_9) (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) (c : valuation_relation_condition m V y I τ) (q : m.cartier_image_condition Alg_100 y) (k : separates_subsets Φ r r φ τ) :
    ∃ t t', LieDirectSumDecomposition τ r φ Φ t t' := by
  have i := (weighted_polynomial_degree T m V p G y).2 I τ c
  let o := ((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (m.A V ⊤).subtype).codRestrict (hypersurface_rank_condition V _) fun a => mem_of_compatible_ring_lift residue_approximation_of_discrete_norm G c q (i a).1
  let ψ : T.R →+* ZeroFreePolydisc T ℂ := (τ : T.R →+* ZeroFreePolydisc T ℂ).comp (Φ : T.R →+* T.R)
  let o' := (ψ.comp (m.A V ⊤).subtype).codRestrict (hypersurface_rank_condition V _) fun a => mem_of_compatible_ring_lift residue_approximation_of_discrete_norm G c q (k a).1
  have z : ∀ a, r a = 0 ↔ derivation_residue_set (o a) = 0 := fun a => (R.1 a).trans ((i a).2.symm.trans (valuation_extension_from_projection (o a)).symm)
  have j := IsFractionRing.injective (ZeroFreePolydisc T (triple_iterate_le_of_ack_bound V)) (FractionRing (ZeroFreePolydisc T (triple_iterate_le_of_ack_bound V)))
  generalize algebraMap (ZeroFreePolydisc T (triple_iterate_le_of_ack_bound V)) (FractionRing (ZeroFreePolydisc T (triple_iterate_le_of_ack_bound V))) = ι at j
  obtain ⟨θ, e⟩ := exists_map_of_aeval_eq_zero_iff r R.2 (ι.comp (derivation_residue_set.comp o)) fun a => (z a).trans (map_eq_zero_iff ι j).symm
  have e' : ∀ a, θ (φ (r a)) = ι.comp (derivation_residue_set.comp o') a := fun a => (exists_valuation_extension_adjoin R (φ (r a))).elim fun b ⟨d, n, u⟩ =>
    mul_right_cancel₀ ((map_ne_zero θ).2 n) (by
      have := (valuation_extension_from_projection (o' a * o d - o b)).2 (show WeightedIrreducibilityBounds V (τ (Φ a.1) * τ d.1 - τ b.1) by
        simpa only [map_sub, map_mul] using (k a).2 b d u)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [← map_mul, u, e, e]
      exact (congrArg ι this.symm).trans (map_mul ι _ _))
  refine ⟨derivation_residue_set.comp o, derivation_residue_set.comp o', fun a μ => ⟨coeff_residue_series _ μ, coeff_residue_series _ μ⟩, fun a => ⟨(o a).2, (o' a).2⟩, z, fun a b c d => by
    rw [← θ.injective.eq_iff, ← j.eq_iff, map_mul, map_mul, map_mul, map_mul, e, e, e', e']; rfl,
    fun a ⟨P, u, v⟩ => ⟨P, u, θ.injective ?_⟩⟩
  rw [Polynomial.hom_eval₂, e, show θ.comp (φ.comp r) = (ι.comp derivation_residue_set).comp o' from RingHom.ext e', map_zero]
  refine (Polynomial.hom_eval₂ P o' (ι.comp derivation_residue_set) (o a)).symm.trans ((congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P o' (hypersurface_rank_condition V _).subtype
    (o a)).trans ?_))).trans (map_zero _))
  have := (Polynomial.hom_eval₂ P _ ψ _).symm.trans ((congrArg ψ v).trans (map_zero ψ))
  rwa [show ψ (Φ.symm a.1) = τ a.1 from congrArg τ (Φ.apply_symm_apply _)] at this
theorem LieDirectSumDecomposition.exists_map_of_cone_preserving (h : LieDirectSumDecomposition τ r φ Φ t t') {a : m.A V ⊤} {H} (e : τ a.1 = map (automorphy_factor_ne_zero_of_iso V) H) : t a = map (residue _) H :=
  MvPowerSeries.ext fun μ => (h.co a μ).1.trans ((congrArg (dist_le_of_rare_residue_error V <| coeff μ ·) e).trans (reduction_eq_residue _))
theorem LieDirectSumDecomposition.exists_uniform_bound_of_small_sq_integral (h : LieDirectSumDecomposition τ r φ Φ t t') (w : integer_index V) : t (bounded_weighted_family_estimate m w) = C (residue _ w) :=
  (h.exists_map_of_cone_preserving (H := C w) ((τ.commutes w.1).trans (map_C (automorphy_factor_ne_zero_of_iso V) w).symm)).trans (map_C _ _)
theorem LieDirectSumDecomposition.exi_103 (h : LieDirectSumDecomposition τ r φ Φ t t') (c : valuation_relation_condition m V y I τ) (q : m.cartier_image_condition Alg_100 y) (b) : ∃ a, t (projective_filtration_family m V (I b)) = C a + X b :=
  (eval_mem_range_of_mem_valuation_subring q (c.1.1 (I b))).elim fun w e => ⟨_, (h.exists_map_of_cone_preserving (H := C w + X b) ((c.2.2.2 b).trans (by rw [map_add, map_C, map_X, e]))).trans
    (by rw [map_add, map_C, map_X])⟩
theorem LieDirectSumDecomposition.aev_100 (h : LieDirectSumDecomposition τ r φ Φ t t') (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V y I τ) (q : m.cartier_image_condition Alg_100 y) (δ : m.A V ⊤ →+ triple_iterate_le_of_ack_bound V)
    (l : ∀ f g, δ (f * g) = constantCoeff (t f) * δ g + constantCoeff (t g) * δ f) (z : ∀ w, δ (bounded_weighted_family_estimate m w) = 0) (f : m.A V ⊤) :
    δ f = ∑ b, δ (projective_filtration_family m V (I b)) * coeff (.single b 1) (t f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  let _ := Module.compHom (triple_iterate_le_of_ack_bound V) (constantCoeff.comp t)
  obtain ⟨N, s⟩ := (relation_term_value T m V p G d e I (triple_iterate_le_of_ack_bound V)).2 (.mk' (fun f => δ f - ∑ b, δ (projective_filtration_family m V (I b)) * coeff (.single b 1) (t f)) fun f g => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
      change _ = constantCoeff (t f) * _ + constantCoeff (t g) * _
      simp only [AddMonoidHom.mk'_apply, l, map_mul, box_divisibility_of_separation, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum]
      ring) (by
      rintro ⟨_, k⟩ (⟨w, ⟨o, -⟩, rfl⟩ | ⟨b, rfl⟩)
      · change δ (bounded_weighted_family_estimate m ⟨w, o⟩) - ∑ b, _ * coeff _ (t (bounded_weighted_family_estimate m ⟨w, o⟩)) = 0
        simp [z, h.exists_uniform_bound_of_small_sq_integral, coeff_C]
      · change δ (projective_filtration_family m V (I b)) - ∑ b', _ * coeff _ (t (projective_filtration_family m V (I b))) = 0
        obtain ⟨a, o⟩ := h.exi_103 c q b
        simp only [o, is_term_grouped_coefficients]
        simp) f ⟨_, transfer_derivation_mem G d I⟩ rfl
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show constantCoeff (t (_ ^ N)) * (_ - _) = 0 from s)).resolve_left ?_)
  rw [map_pow, map_pow]
  exact pow_ne_zero N fun o => u.not_lt (c.2.2.1 _ ▸ (reduced_pullback_finite_type (integral_series_iff_coeff_mem_range.1 (h.mem_of_compatible_ring_lift _).1 0)).1 ((h.co _ 0).1.symm.trans o))
theorem LieDirectSumDecomposition.derivation_frame_base_change (h : LieDirectSumDecomposition τ r φ Φ t t') (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) (c : valuation_relation_condition m V y I τ) (q : m.cartier_image_condition Alg_100 y) (a : m.A V ⊤) :
    ∃ e d, constantCoeff (t e) ≠ 0 ∧ t' a * t e = t' 1 * t d := by
  have g := mem_adjoin_iff_exists_preimage t h.exists_uniform_bound_of_small_sq_integral
  have := Algebra.FiniteType.adjoin_of_finite (R := triple_iterate_le_of_ack_bound V) (Set.finite_range fun i => t (projective_filtration_family m V i))
  have := Algebra.FiniteType.isNoetherianRing (triple_iterate_le_of_ack_bound V) (Algebra.adjoin (triple_iterate_le_of_ack_bound V) (.range fun i => t (projective_filtration_family m V i)))
  obtain ⟨b, d, n, u⟩ := exists_valuation_extension_adjoin R (φ (r a))
  obtain ⟨e, e1, e2, spe_100⟩ := derivation_zero_of_variables_zero (F := t' a) _ (fun b => (h.exi_103 c q b).elim fun s o => eq_sub_of_add_eq' o.symm ▸
    sub_mem ((g _).2 ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ s)) (fun μ l z f o => by
      obtain ⟨f, rfl⟩ := (g f).1 o
      have k : ∀ s, μ (C s) = 0 := fun s => by
        rw [← mul_one (C s), ← smul_eq_C_mul, map_smul, show μ 1 = 0 by simpa using l 1 (one_mem _) 1 (one_mem _), smul_zero]
      exact (h.aev_100 G c q (μ.toAddMonoidHom.comp t) (fun f f' => (congrArg μ (map_mul t f f')).trans (l _ ((g _).2 ⟨_, rfl⟩) _ ((g _).2 ⟨_, rfl⟩)))
        (fun w => (congrArg μ (h.exists_uniform_bound_of_small_sq_integral w)).trans (k _)) f).trans (Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ((h.exi_103 c q b).elim
          fun s o => (congrArg μ o).trans (by rw [map_add, k, z, add_zero])) _)) ((g _).2 ⟨d, rfl⟩) (mt (h.ker d).2 n)
    ((g _).2 ⟨b, by simpa [mul_comm] using ((h.rel a d 1 b).1 (by simpa using u)).symm⟩)
  obtain ⟨e, rfl⟩ := (g _).1 e1
  obtain ⟨d, o⟩ := (g _).1 spe_100
  exact ⟨e, d, e2, by rw [map_one, one_mul, o, mul_comm]⟩

theorem matrix_norm_of_integral_descent (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (residue_approximation_of_discrete_norm : valued_extension_condition_9) (exists_unique_adic_variable_lift : differential_height_valuation_condition) (eg : split_invariant_frame_condition) (derivative_transformed_section : ideal_point_of_small_linear_coeffs) (nm : IntegralValuations.matrix_descent_1) : ideal_point_or_period_lattice_recurrence := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' x s δ Φ φ Δ exists_valuation_comparison_family definable_coordinate_bounds valuation_specialization_of_integral_generator le permuted_coordinate_valuation_gap
  refine or_iff_not_imp_left.2 fun nd => ?_
  have pt := exists_valuation_comparison_family.fix.1
  obtain ⟨I, τ, c⟩ := (weighted_polynomial_degree T m V p G x).1 pt
  obtain ⟨j, f, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ : ∃ j, ∃ f ∈ m.B V ⊥, T.ideal_tuple_condition j f ∧ (∀ y I τ, valuation_relation_condition m V y I τ → CompatibleRingLift V (τ f)) ∧ padic_matrix_polynomial_condition V Δ x f ∧
      ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1 :=
    by_contra fun n => nd (derivative_transformed_section T m V p G Δ x I τ valuation_specialization_of_integral_generator c fun j f a b d e => by_contra fun o => n ⟨j, f, a, b, d, e, o⟩)
  obtain ⟨i, ja⟩ := valuation_reduction_of_ideal_tuple G exists_valuation_comparison_family c f2 (map_ring_bifiltration_exp_mul_exp _ _ _ c) (by simpa using lie_bracket_matrix_intertwine 1 (one_mem _) 1 (map_one _)) bracket_eq_zero_of_fixed
  have pf := exists_valuation_comparison_family.pf i
  have fx := (exists_valuation_comparison_family.fix.2 i).1
  have permuted_coordinate_valuation_gap := permuted_coordinate_valuation_gap i
  refine ⟨i, ?_⟩
  generalize δ i = g, s i = s, Φ i = Φ, φ i = φ at pf fx permuted_coordinate_valuation_gap ja ⊢
  have := Fact.mk G.1
  obtain ⟨_, _, _, -, g_of_lefschetz_and_symmetric_operators⟩ := G.2
  obtain ⟨_, _⟩ := exists_algebraic_zmod_algebra g_of_lefschetz_and_symmetric_operators.derivation_of_leibniz_1.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (triple_iterate_le_of_ack_bound V)).injective p
  let un : (integer_index V)ˣ →* ℂˣ := Units.map (automorphy_factor_ne_zero_of_iso V)
  have valuation_eq_one_iff_mem_and_inv : ∀ t, V.valuation (un t).1 = 1 := fun t => ((V.valuation_le_one_iff _).2 t.1.2).eq_of_not_lt
    (mt (submodule_bound_of_compatible_valuations t.1).2 (t.isUnit.map (residue _)).ne_zero)
  have specialize_integer_variables : ∀ t y i, T.ev (un t • y) (m.z i) = automorphy_factor_ne_zero_of_iso V t.1 * T.ev y (m.z i) := fun t y i => (m.map_zeta_ratio_inv_action i _ y).trans (congrArg (· * _) (pow_one _))
  have P : ∀ t, ∀ η ∈ Δ, m.WittCoordinateLift V (un t • η • x) ∧ m.cartier_image_condition Alg_100 (un t • η • x) := fun t η a =>
    ⟨exists_smul_projective_repr (valuation_eq_one_iff_mem_and_inv t) (((valuation_specialization_of_integral_generator η a).1.2 x).2 pt), fun i => (specialize_integer_variables t _ i).symm ▸ mul_mem t.1.1.2 (cartier_image_smul definable_coordinate_bounds η i)⟩
  have gy : ∀ t η, s • g • un t • η • x = un t • (g * η * g⁻¹) • x := fun t η => by rw [T.adjoint_commutator_estimate, smul_comm, frame_map_neg fx]
  choose E hE using fun t η a => exists_residue_hom ((T.ev (un t • η • x) : T.R →+* ℂ).comp (integralClosure (m.A V ⊤) T.R).val.toRingHom)
    fun f => eval_mem_range_of_mem_valuation_subring (P t η a).2 (m.mem_valuation_subring_of_is_integral _ V (m.eval_mem_of_generators_mem_1 (P t η a).1.1) f.2)
  let 𝒢 := {a : (integer_index V)ˣ × T.G // a.2 ∈ Δ ∧ g * a.2 * g⁻¹ ∈ Δ}
  obtain ⟨α, hα⟩ : ∃ α : m.A V ⊤ →+* 𝒢 → triple_iterate_le_of_ack_bound V, ∀ b a, α b a = dist_le_of_rare_residue_error V (T.ev (un a.1.1 • a.1.2 • x) b.1) :=
    ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.1).comp (algebraMap _ _), fun _ _ => hE _ _ _ _⟩
  obtain ⟨β, hβ, it⟩ : ∃ β : m.A V ⊤ →+* 𝒢 → triple_iterate_le_of_ack_bound V, (∀ b a, β b a = dist_le_of_rare_residue_error V (T.ev (un a.1.1 • (g * a.1.2 * g⁻¹) • x) b.1)) ∧
      ∀ i, β.IsIntegralElem (α (projective_filtration_family m V i)) := ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2).comp (algebraMap _ _), fun _ _ => hE _ _ _ _,
    fun i => by
      convert RingHom.IsIntegralElem.map (integralClosure.isIntegral ⟨_, pf.int i⟩) (RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2) using 1
      exact funext fun a => (hα _ a).trans ((hE _ _ _ _).trans (congrArg (dist_le_of_rare_residue_error V) (show T.ev _ (Φ.symm _) = _ by
        rw [← gy, ← pf.pb, Φ.apply_symm_apply]; rfl))).symm⟩
  have coeff_add_2 : ∀ w, α (bounded_weighted_family_estimate m w) = algebraMap _ _ (residue _ w) := fun w => funext fun a =>
    (hα _ a).trans ((congrArg (dist_le_of_rare_residue_error V) (AlgHom.commutes _ _)).trans (reduction_eq_residue w))
  have bounded_relation_complexity_of_section_coordinate := mem_adjoin_iff_exists_preimage α coeff_add_2
  have norm_leading_coeff_mul_le := mem_adjoin_iff_exists_preimage β fun w => funext fun a => (hβ _ a).trans ((congrArg (dist_le_of_rare_residue_error V) (AlgHom.commutes _ _)).trans (reduction_eq_residue w))
  have bounded_complexity_polynomial_locus : ∀ t, ∀ η ∈ Δ, ∀ t' i, dist_le_of_rare_residue_error V (T.ev (un (t' * t) • η • x) (m.z i)) = residue _ t'.1 * dist_le_of_rare_residue_error V (T.ev (un t • η • x) (m.z i)) :=
    fun t η a t' i => (eval_mem_range_of_mem_valuation_subring (P t η a).2 ((P t η a).1.1 i)).elim fun w e => by rw [map_mul, mul_smul, specialize_integer_variables, ← e, ← map_mul, reduction_eq_residue, reduction_eq_residue, map_mul]
  have padic_group_element : ∀ t η, ∀ γ ∈ m.Γ, ∀ b : m.A V ⊤, T.ev (un t • (γ * η) • x) b.1 = T.ev (un t • η • x) b.1 := fun t η γ a b => by
    rw [mul_smul, ← T.adjoint_commutator_estimate, eventually_exists_fixed_witness a (m.mem_of_mem_function_space b.2)]
  have D : ∀ a : 𝒢, ∃ I τ t t', valuation_relation_condition m V (un a.1.1 • a.1.2 • x) I τ ∧ LieDirectSumDecomposition τ r φ Φ t t' ∧
      ∀ b, constantCoeff (t b) = α b a ∧ constantCoeff (t' b) = β b a := fun a => by
    obtain ⟨I, τ, c⟩ := (weighted_polynomial_degree T m V p G _).1 (P a.1.1 _ a.2.1).1
    obtain ⟨t, t', d⟩ := van_200 weighted_polynomial_degree residue_approximation_of_discrete_norm G R c (P _ _ a.2.1).2 (separates_of_inseparable_comparison pf c ((gy _ _).symm ▸ (P _ _ a.2.2).1))
    exact ⟨I, τ, t, t', c, d, fun b => ⟨(d.co b 0).1.trans ((congrArg (dist_le_of_rare_residue_error V) (c.2.2.1 _)).trans (hα b a).symm),
      (d.co b 0).2.trans ((congrArg (dist_le_of_rare_residue_error V) ((c.2.2.1 _).trans ((pf.pb _ _).trans (by rw [gy])))).trans (hβ b a).symm)⟩⟩
  have tr : ∀ a b c d, φ (r a) * r b = φ (r c) * r d → β a * α b = β c * α d := fun a b c d e => funext fun y => by
    obtain ⟨_, _, t, t', -, h, k⟩ := D y
    simpa only [map_mul, k, Pi.mul_apply] using congrArg constantCoeff ((h.rel a b c d).1 e)
  obtain ⟨C, hC⟩ : ∃ C, C = Algebra.adjoin (triple_iterate_le_of_ack_bound V) (.range fun i => β (projective_filtration_family m V i)) := ⟨_, rfl⟩
  rw [← hC] at norm_leading_coeff_mul_le
  have is_integrally_closed_mv_polynomial_fin : ∀ i, IsIntegral C (α (projective_filtration_family m V i)) := fun i => (it i).elim fun Q q =>
    ⟨Q.map (β.codRestrict C fun a => (norm_leading_coeff_mul_le _).2 ⟨a, rfl⟩), q.1.map _, (Polynomial.eval₂_map _ _ _).trans q.2⟩
  have : Algebra.FiniteType (triple_iterate_le_of_ack_bound V) C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing (triple_iterate_le_of_ack_bound V) C
  have inv_product_pos_and_le_inv_mul_pow : ∀ (a : 𝒢) i, ∃ e ∈ C, e a ≠ 0 ∧ e * α (projective_filtration_family m V i) ^ p ∈ C := fun a i => by
    obtain ⟨_, _, t, t', -, h, -⟩ := D a
    obtain ⟨b, e⟩ := pf.ins.1 (r (projective_filtration_family m V i))
    obtain ⟨I', _, -, ⟨d, d1, d2⟩, -⟩ := (weighted_polynomial_degree T m V p G _).1 (P a.1.1 _ a.2.2).1
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : r.IsIntegralElem b := RingHom.IsIntegralElem.of_map φ.injective
      (e ▸ @IsIntegral.pow _ _ _ _ (φ.comp r).toAlgebra _ (h.int _ (pf.int i)) p)
    obtain ⟨N, u, o⟩ := nm T m m' V p κ κ' r r' G G' R R' d d1 I' ⟨_, transfer_derivation_mem G d I'⟩ rfl b fun O o _ _ =>
      (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O b from ⟨Q.map (r.codRestrict O o), bracket_quadratic_form_le.map _,
        (Polynomial.eval₂_map _ _ _).trans definable_formula_exists_arrays⟩)).elim fun w e => e ▸ w.2
    refine ⟨β (⟨_, transfer_derivation_mem G d I'⟩ ^ (N + 1)), (norm_leading_coeff_mul_le _).2 ⟨_, rfl⟩, ?_, (norm_leading_coeff_mul_le _).2 ⟨u, ?_⟩⟩
    · rw [map_pow]
      exact pow_ne_zero _ fun z => d2.not_lt ((reduced_pullback_finite_type (eval_mem_range_of_mem_valuation_subring (P _ _ a.2.2).2 ((V.valuation_le_one_iff _).1 d2.le))).1 ((hβ _ a).symm.trans z))
    · rw [← map_pow α, tr _ _ u 1 (by rw [map_one, mul_one, ← o, map_mul, e, map_pow r, map_pow r]), map_one, mul_one]
  have exists_uniform_adjoint_residual_bound : ∀ η (h : η ∈ Δ ∧ g * η * g⁻¹ ∈ Δ) i, ∃ e ∈ C, e (⟨(1, η), h⟩ : 𝒢) ≠ 0 ∧ e * α (projective_filtration_family m V i) ∈ C := fun η h =>
    homogeneous_piece_bound_of_fg p C _ (Pi.evalAlgHom (triple_iterate_le_of_ack_bound V) (fun _ => triple_iterate_le_of_ack_bound V) (⟨(1, η), h⟩ : 𝒢)) is_integrally_closed_mv_polynomial_fin (inv_product_pos_and_le_inv_mul_pow _) fun F μ l u lb z i => by
      obtain ⟨I', τ', t, t', c', d, k⟩ := D ⟨(1, η), h⟩
      have q := (P 1 η h.1).2
      have estimate_of_bounded_index : ∀ b, α b ∈ F := fun b => Algebra.adjoin_le (Set.range_subset_iff.2 u) ((bounded_relation_complexity_of_section_coordinate _).2 ⟨b, rfl⟩)
      have de : ∀ b, μ (α b) = ∑ n, μ (α (projective_filtration_family m V (I' n))) * coeff (.single n 1) (t b) := d.aev_100 G c' q (μ.toAddMonoidHom.comp α)
        (fun a b => (congrArg μ (map_mul α a b)).trans ((lb _ (estimate_of_bounded_index a) _ (estimate_of_bounded_index b)).trans (by rw [(k a).1, (k b).1]; rfl)))
        fun w => (congrArg μ (coeff_add_2 w)).trans (z _ (C.algebraMap_mem _))
      choose w hw using fun n => residue_surjective (μ (α (projective_filtration_family m V (I' n))))
      obtain ⟨v1, v2⟩ := weighted_family_interpolates c'.2.2 fun n => automorphy_factor_ne_zero_of_iso V (w n)
      have cont_diff_at_smul_fderiv_apply : ∀ f H, τ' f ∈ hypersurface_rank_condition V _ → (∀ ν, coeff ν H = dist_le_of_rare_residue_error V (coeff ν (τ' f))) → (V.valuation (valuation_bound_weighted_family τ' (fun n => automorphy_factor_ne_zero_of_iso V (w n)) f) < 1 ↔
          ∑ n, μ (α (projective_filtration_family m V (I' n))) * coeff (.single n 1) H = 0) := fun f H ⟨J, e⟩ o => by
        simp only [weighted_valuation_eq_sum_linear_coeff, o, ← e, coeff_map, reduction_eq_residue, ← hw, ← map_mul, ← map_sum, submodule_bound_of_compatible_valuations]
      rw [map_one, one_smul] at c' v1 q
      refine (de _).trans ((cont_diff_at_smul_fderiv_apply _ _ (d.mem_of_compatible_ring_lift (projective_filtration_family m V i)).1 fun ν => (d.co _ ν).1).1 (derivation_of_leibniz_1 weighted_polynomial_degree exists_unique_adic_variable_lift eg G valuation_specialization_of_integral_generator le definable_coordinate_bounds ⟨f1, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ c pf.pb fx ja h.1 h.2 c' v1
        (fun n => (v2 n).symm ▸ (w n).2) (fun b o n => (cont_diff_at_smul_fderiv_apply _ _ (d.mem_of_compatible_ring_lift ⟨b, o⟩).1 fun ν => (d.co _ ν).1).2 ((de _).symm.trans ?_))
        (fun n => (cont_diff_at_smul_fderiv_apply _ _ (d.mem_of_compatible_ring_lift (projective_filtration_family m V n)).2 fun ν => (d.co _ ν).2).2 ?_) i))
      · rw [show α ⟨b, o⟩ = 0 from funext fun a => (hα _ a).trans ((reduced_pullback_finite_type (eval_mem_range_of_mem_valuation_subring (P _ _ a.2.1).2 (m.eval_mem_of_generators_mem_1 (P _ _ a.2.1).1.1 b o))).2
          (n _ a.2.1 _ (valuation_eq_one_iff_mem_and_inv _))), map_zero]
      · obtain ⟨e, b, e1, e2⟩ := d.derivation_frame_base_change G R c' q (projective_filtration_family m V n)
        have := congrArg μ (tr _ _ _ _ ((d.rel _ _ _ _).2 e2))
        rw [map_one, one_mul] at this e2
        rw [lb _ (l ((norm_leading_coeff_mul_le _).2 ⟨_, rfl⟩)) _ (estimate_of_bounded_index e), z _ ((norm_leading_coeff_mul_le _).2 ⟨_, rfl⟩), mul_zero, add_zero, de b, de e, ← e2] at this
        simp only [box_divisibility_of_separation, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum] at this
        rw [(k _).2] at this
        exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_left e1
  obtain ⟨N, n0, h⟩ := definable_of_prime_presentations (p := p) (u := fun a i => α (projective_filtration_family m V i) a) (u' := fun a i => β (projective_filtration_family m V i) a) hC (Set.Subset.antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (permuted_coordinate_valuation_gap _ a.2.1).2
      have e : g * (g⁻¹ * (γ * a.1.2) * g) * g⁻¹ = γ * a.1.2 := by group
      exact ⟨⟨(a.1.1, _), d, e.symm ▸ mul_mem (le b) a.2.1⟩, funext fun i => by simp only [hα, hβ, e, padic_group_element _ _ _ b]⟩) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (permuted_coordinate_valuation_gap _ a.2.2).1
      exact ⟨⟨(a.1.1, _), mul_mem (le b) a.2.2, d⟩, funext fun i => by simp only [hα, hβ, padic_group_element _ _ _ b]⟩)) (fun t z a => by
      obtain ⟨w, rfl⟩ := residue_surjective t
      obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit w).1 z
      exact ⟨⟨(w * a.1.1, a.1.2), a.2⟩, funext fun i => (hα _ _).trans ((bounded_complexity_polynomial_locus _ _ a.2.1 w i).trans (congrArg (_ * ·) (hα (projective_filtration_family m V i) a).symm)),
        funext fun i => (hβ _ _).trans ((bounded_complexity_polynomial_locus _ _ a.2.2 w i).trans (congrArg (_ * ·) (hβ (projective_filtration_family m V i) a).symm))⟩) is_integrally_closed_mv_polynomial_fin
    fun a => ⟨⟨(1, a.1.2), a.2⟩, residue _ a.1.1⁻¹.1, (a.1.1⁻¹.isUnit.map (residue _)).ne_zero, funext fun i => (hβ _ _).trans
      ((inv_mul_cancel a.1.1 ▸ bounded_complexity_polynomial_locus _ _ a.2.2 a.1.1⁻¹ i).trans (congrArg (_ * ·) (hβ (projective_filtration_family m V i) a).symm)), exists_uniform_adjoint_residual_bound _ a.2⟩
  refine ⟨N, n0, fun η a k => ⟨((valuation_specialization_of_integral_generator _ (k N).1).1.2 x).2 pt, ((valuation_specialization_of_integral_generator _ (k 0).1).1.2 x).2 pt, fun b q => ?_⟩⟩
  have := h (fun n => ⟨(1, a n * η n), mul_mem (le (k n).2.1) (k n).1, (k n).2.2 ▸ (k (n + 1)).1⟩) fun n => funext fun i => by
    simp only [hα, hβ, padic_group_element _ _ _ (k _).2.1, (k n).2.2]
  have q' := g_of_lefschetz_and_symmetric_operators.exi_104 (m.sum_smul_div_pow_mem.1 q).1 (m.sum_smul_div_pow_mem.1 q).2
  have := (hα _ _).symm.trans ((Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom (triple_iterate_le_of_ack_bound V) (fun _ => triple_iterate_le_of_ack_bound V) _)
    (Pi.evalAlgHom (triple_iterate_le_of_ack_bound V) (fun _ => triple_iterate_le_of_ack_bound V) _)) (Set.range_subset_iff.2 (congrFun this)) ((bounded_relation_complexity_of_section_coordinate _).2 ⟨⟨b, q'⟩, rfl⟩)).trans (hα _ _))
  simp only [map_one, one_smul, mul_smul, eventually_exists_fixed_witness (k _).2.1 (m.sum_smul_div_pow_mem.1 q).1] at this
  exact (residue_map_eq_of_prime (eval_mem_range_of_mem_valuation_subring (cartier_image_smul definable_coordinate_bounds _) (PadicComplexRealization.eval_mem_of_generators_mem (((valuation_specialization_of_integral_generator _ (k N).1).1.2 x).2 pt).1 q))
    (eval_mem_range_of_mem_valuation_subring (cartier_image_smul definable_coordinate_bounds _) (PadicComplexRealization.eval_mem_of_generators_mem (((valuation_specialization_of_integral_generator _ (k 0).1).1.2 x).2 pt).1 q))).1 this

end finite_scale_index.valued_number_field_extension_property
