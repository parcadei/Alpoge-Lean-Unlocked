import P.LocalizationRelationOfWeightedSumEqZer_M00373
import P.ExistsGenericExtension_M48009

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.dist_le_of_observable_family_close.T Matrix
variable {T : CompatibleLevelOperators} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def eval_translated_entry (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.ideal_tuple_condition j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem exi_112 (map_zeta_ratio_inv_action : T.ideal_tuple_condition 1 z) (z0 : z ≠ 0) : ∃ ε, eval_translated_entry z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.recursive_weight_bound : T.R →+* _)
  have k : ∀ j f, T.ideal_tuple_condition j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, weight_eq_monomial h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
    rw [map_sum]
    exact sum_mem fun j _ => (T.mem_range_iff_exists_quotient _).2 ⟨j, g j, z ^ j, a j, by have := total_degree_pow_le_of_mul_le map_zeta_ratio_inv_action j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem eval_translated_entry.mul (e : eval_translated_entry z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [local_inclusion_injective (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have symmetric_shear_conjugation := (map_ne_zero_iff _ local_inclusion_injective).2 c
  have z0 := (map_ne_zero_iff _ local_inclusion_injective).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (local_inclusion_injective (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero symmetric_shear_conjugation (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem tangent_minor_cross_identity {a b : T.R} {j : ℕ} (u : T.ideal_tuple_condition j a) (v : T.ideal_tuple_condition j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.mem_range_iff_exists_quotient _).2 ⟨j, a, b, u, v, rfl⟩
theorem derivation_algebraic_eq_zero_1 {F : Type} [Field F] (c : Alg_100 →+* F) (d : Derivation ℤ F F) (a : Alg_100) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem derivation_localization_mem {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (exists_unique_adic_variable_lift : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := derivation_extension_mem exists_unique_adic_variable_lift _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace PadicComplexRealization
theorem monomial_valuation_one_iff {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.compare_compatible_matrix_images c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem witt_coordinate_lift_iff : m.WittCoordinateLift V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => monomial_valuation_one_iff (T.ev x : T.R →+* ℂ) V h c
theorem ultrametric_theta_torsion_criterion {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.common_positive_degree.1.ne' (by rw [← m.common_positive_degree.2 c k, z, map_zero])
theorem eval_chart_coordinate (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.map_zeta_ratio_inv_action i t x).trans (by rw [pow_one])
theorem ne_zero_of_order_eq_one (m : T.PadicComplexRealization) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1; (ultrametric_theta_torsion_criterion a).imp b
theorem exists_maximal_valuation_coordinate_1 : (∃ t : ℂˣ, m.WittCoordinateLift V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [witt_coordinate_lift_iff, eval_chart_coordinate, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := ultrametric_theta_torsion_criterion k
  obtain ⟨j, n⟩ := m.ne_zero_of_order_eq_one x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem WittCoordinateLift.exists_adjoin_coeffs_of_valuation_cover (a : m.WittCoordinateLift V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.WittCoordinateLift V (t • x) := by
  simpa only [witt_coordinate_lift_iff, eval_chart_coordinate, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem coordinate_lift_of_unit_smul (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.WittCoordinateLift V x)
    {t : ℂˣ} (d : m'.WittCoordinateLift V (t • g • x)) : m'.WittCoordinateLift V (g • x) := by
  obtain ⟨_, k, u⟩ := (witt_coordinate_lift_iff.1 c).2
  obtain ⟨i, r⟩ := ultrametric_theta_torsion_criterion k
  obtain ⟨_, k', u'⟩ := (witt_coordinate_lift_iff.1 d).2
  obtain ⟨j, r'⟩ := ultrametric_theta_torsion_criterion k'
  have e := (V.valuation_le_one_iff _).2 (m'.mem_valuation_subring_of_is_integral (T.ev (t • g • x) : T.R →+* ℂ) V (m'.eval_mem_of_generators_mem_1 d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.adjoint_commutator_estimate, T.eval_smul_transform, eval_chart_coordinate, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, eval_action, inv_inv] at e'
  rw [eval_chart_coordinate] at v
  simpa using d.exists_adjoin_coeffs_of_valuation_cover (t := t⁻¹) (by simp [(SiegelGeometry.ArithmeticMatrixTheory.valuation_eq_one_of_mul _ e e' v).1])
theorem ordered_family_iso_of_lift (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.WittCoordinateLift V x → m'.WittCoordinateLift V (g • x)) (d : ∀ x, m'.WittCoordinateLift V x → m.WittCoordinateLift V (g⁻¹ • x)) : m.OrderedFamilyIso V m' g := by
  have k : ∀ (m m' : T.PadicComplexRealization) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.sum_smul_div_pow_mem.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.integral_elem_map (T.ρ g : T.R →+* T.R) (m.generated_subring_le
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.derivation_variable_mem_supported v⟩ : m'.A V ⊤))) b) (m.sum_smul_div_pow_mem.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem eval_mem_valuation_ring_of_maximal {i : m.κ} (e : eval_translated_entry (m.z i) ε) (hc : ∀ c : Alg_100, (c : ℂ) ∈ V → T.ι (algebraMap Alg_100 T.R c) ∈ w)
    (homogeneous_relation_matrix : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.generated_subring_le (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (algebra_map_mem_level_zero c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.map_zeta_ratio_inv_action j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (homogeneous_relation_matrix j) zero_le
theorem eval_jacobian_eq_div_pow (e : eval_translated_entry z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => tangent_minor_cross_identity (m.map_zeta_ratio_inv_action (I b.succ)) (m.map_zeta_ratio_inv_action (I 0))
  have q := (m.jac I t ht).trans (by rw [compact_chart_density_gluing, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action (I 0)) (T.k * (T.n + 1))) T.denominator_ne_zero_and_spec.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace Num_100
variable (h : m.Num_100 V K π s p)
include h
theorem exists_character_of_unit_valuation (u : m.ValuationIntegralityCriterion V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.compare_compatible_matrix_images c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.exists_bounded_eliminant_of_invariant_family; ⟨c, k, u.exists_adjoin_coeffs_of_valuation_cover (a := ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩) fun z => (eval_specialization_eq_eval_1 a z).ne b⟩
theorem exists_chart_for_parameter_fiber (hc : ∀ c : Alg_100, (c : ℂ) ∈ V → T.ι (algebraMap Alg_100 T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (homogeneous_relation_matrix : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.compact_chart_density_gluing t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := ultrametric_theta_torsion_criterion k
  obtain ⟨j, n⟩ := m.ne_zero_of_order_eq_one h.exists_bounded_eliminant_of_invariant_family.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using homogeneous_relation_matrix i r j, map_zero])
  obtain ⟨ε, e⟩ := exi_112 (m.map_zeta_ratio_inv_action i) fun z => v0 (by simp [z])
  have a := eval_mem_valuation_ring_of_maximal (K := K) e hc (homogeneous_relation_matrix i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have specialize_integer_variables : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.map_zeta_ratio_inv_action j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, antilinear_part_eq⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) antilinear_part_eq
    simp only [map_pow, (monomial_valuation_one_iff (T.φ.comp ε) w (fun j => a _ (m.coordinate_mem_of_irreducible_chart V j)) c).2 fun j t => (specialize_integer_variables j).2 (le_antisymm (homogeneous_relation_matrix i r j) (homogeneous_relation_matrix j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.coordinate_mem_of_irreducible_chart V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := SiegelGeometry.ArithmeticMatrixTheory.valuation_eq_one_of_mul _ (le _ (m.coordinate_mem_of_irreducible_chart V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => tangent_minor_cross_identity (m.map_zeta_ratio_inv_action (I b.succ)) (m.map_zeta_ratio_inv_action (I 0))
  rw [specialize_integer_variables] at u1
  rw [eval_jacobian_eq_div_pow e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at mem_subfield_of_algebraic_sequence
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ homogeneous_relation_matrix i r j, mem_subfield_of_algebraic_sequence.trans u1.symm⟩
theorem aev_100 (le : A ≤ m.Γ) (exists_unique_adic_variable_lift : m.SplitInvariantFrame V A) (u : m.ValuationIntegralityCriterion V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (map_zeta_ratio_inv_action : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.compact_chart_density_gluing t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.exists_base_coordinates_of_galois_stable_line A) (hb : b ∈ T.exists_base_coordinates_of_galois_stable_line A) (exi_122 : b ≠ 0) {j : ℕ} (a1 : T.ideal_tuple_condition j a) (evr_100 : T.ideal_tuple_condition j b) (e : T.φ y = T.ι a / T.ι b)
    (period_form_pairing : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.exists_character_of_unit_valuation u
  obtain ⟨l, exists_unique_adic_variable_lift⟩ := exists_unique_adic_variable_lift
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at map_zeta_ratio_inv_action
  obtain ⟨ε, f670928⟩ := exi_112 (m.map_zeta_ratio_inv_action (I 0)) fun z => z0 (by simp [z])
  have eA := eval_mem_valuation_ring_of_maximal (K := ⊤) f670928 (fun c => (u.algebraic_relation_of_cofinite_specializations c).2) fun j => map_zeta_ratio_inv_action ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.coordinate_mem_of_irreducible_chart V j⟩).1
  have ev : ∀ j f, T.ideal_tuple_condition j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [f670928.2 j f q, map_div₀, map_pow, map_zeta_ratio_inv_action, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => derivation_localization_mem T.φ w d f (ε.comp j)
  have pow_mul_unit_identity := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.exists_unique_adic_variable_lift ⊤ le_top c k I ⟨_, mul_mem (m.mem_submonoid_of_conjugate_period_lattice V c) (mul_mem (m.coordinate_mem_of_irreducible_chart V _)
    (m.subspace_le_top_image (h.gen.1 I)))⟩ (m.truncated_cubic_coefficient_le V) (fun b => ⟨_, m.coordinate_mem_of_irreducible_chart V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.monomial_degree_condition c), ev _ _ (m.map_zeta_ratio_inv_action _), eval_jacobian_eq_div_pow f670928, m.jac I t ht, map_div₀, map_pow, c1, map_zeta_ratio_inv_action, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (derivation_algebraic_eq_zero_1 (ε.comp (algebraMap Alg_100 T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.coordinate_mem_of_irreducible_chart V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((f670928.2 1 _ (m.map_zeta_ratio_inv_action _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((f670928.2 1 _ (m.map_zeta_ratio_inv_action _)).trans (by rw [pow_one, ht]))]; exact dt b
  have finite_intersection_property := key _ (m.B V A).subtype _ (fun b => m.mem_valuation_subring_of_is_integral (T.φ.comp ε) w eA (m.sum_smul_div_pow_mem.1 b.2).2)
    (etale_comp_localization_of_away_map (exists_unique_adic_variable_lift c k ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ rfl).1) ((ev _ _ (m.monomial_degree_condition c)).trans c1) fun a => by
      rw [filtration_inf_bound]; exact (show T.φ (d (ε a.1)) ∈ w from pow_mul_unit_identity a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.exists_column_choice_for_det_product le u ha hb exi_122 (e ▸ period_form_pairing)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.recursive_weight_bound s).coeff i)) = 1 := by
    by_contra! n
    rw [← weight_polynomial_eval_one s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.sum_smul_div_pow_mem.1 (coeff_recursive_weight_mem s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.recursive_weight_bound y).coeff (i + j))) q
  simp only [map_mul, weight_eq_monomial a1, weight_eq_monomial evr_100, Polynomial.coeff_mul_monomial] at q'
  have mul_106 : T.φ (d (ε ((T.recursive_weight_bound s).coeff i))) ∈ w := finite_intersection_property ⟨_, coeff_recursive_weight_mem s1 i⟩
  have shifted_commutator_sandwich_eq_zero := finite_intersection_property ⟨_, coeff_recursive_weight_mem r1 i⟩
  rw [Subring.subtype_apply, f670928.mul (t := y) (b := (T.recursive_weight_bound s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ local_inclusion_injective).2 exi_122), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem period_form_pairing mul_106), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (recursive_coeff_mem_1 s i), hi, one_mul] at shifted_commutator_sandwich_eq_zero
  exact (w.valuation_le_one_iff _).1 shifted_commutator_sandwich_eq_zero
theorem val_151 (can : T.measure_compatibility) (h' : m'.Num_100 V K' π' s' p) (le : A ≤ m.Γ) (exists_unique_adic_variable_lift : m.SplitInvariantFrame V A) (exists_alg_equiv_of_fixed_values : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.ValuationIntegralityCriterion V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.integral_field_realization_norm_of_coords fun w u => by
  classical
  have mixed_monomial_reconstruction := fun i => (u ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩).1
  obtain ⟨c, k, c1⟩ := h.exists_character_of_unit_valuation u
  rw [monomial_valuation_one_iff T.ι w mixed_monomial_reconstruction] at c1
  obtain ⟨I, t, ht, -, homogeneous_relation_matrix, v⟩ := h.exists_chart_for_parameter_fiber (fun c => (u.algebraic_relation_of_cofinite_specializations c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (mixed_monomial_reconstruction j)
  have map_zeta_ratio_inv_action := le_antisymm ((w.valuation_le_one_iff _).2 (mixed_monomial_reconstruction (I 0))) (let ⟨i, r⟩ := ultrametric_theta_torsion_criterion k; c1 i r ▸ homogeneous_relation_matrix i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have odd_box_size_mul_square : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := ext_apply_inclusion _
  obtain ⟨c', k', h_loc_10280⟩ := ce w u
  obtain ⟨I', t', ht', n', h_loc_10280, v'⟩ := h'.exists_chart_for_parameter_fiber (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [odd_box_size_mul_square, AlgEquiv.commutes]; exact (u.algebraic_relation_of_cofinite_specializations c).2 r) k' fun i r j => by rw [SiegelGeometry.ArithmeticMatrixTheory.residue_finrank_bound_of_degree, odd_box_size_mul_square, odd_box_size_mul_square]; exact h_loc_10280 i r j
  simp only [SiegelGeometry.ArithmeticMatrixTheory.residue_finrank_bound_of_degree, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, odd_box_size_mul_square] at h_loc_10280 v'
  choose y hy using fun b : Fin T.n => tangent_minor_cross_identity (ideal_tuple_condition_action (g := g⁻¹) (m'.map_zeta_ratio_inv_action (I' b.succ))) (ideal_tuple_condition_action (g := g⁻¹) (m'.map_zeta_ratio_inv_action (I' 0)))
  have e1 : T.compact_chart_density_gluing y = E (T.compact_chart_density_gluing t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← odd_box_size_mul_square, ← odd_box_size_mul_square, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun i a r => by
    rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, m'.mem_subgroup_space_of_mem_top i _ (exists_alg_equiv_of_fixed_values a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [compact_chart_density_gluing, z, T.kpos.ne', map_zeta_ratio_inv_action] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have iterated_directional_deriv : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.aev_100 le exists_unique_adic_variable_lift u ht map_zeta_ratio_inv_action (v.trans map_zeta_ratio_inv_action) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (ideal_tuple_condition_action (m'.map_zeta_ratio_inv_action _)) (ideal_tuple_condition_action (m'.map_zeta_ratio_inv_action _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (h_loc_10280 _) zero_le
  refine (w.valuation_le_one_iff _).1 ((h_loc_10280 j).trans ?_)
  rw [← v', ← e1, compact_chart_density_gluing, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← compact_chart_density_gluing, map_mul, v, map_zeta_ratio_inv_action, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem iterated_directional_deriv _
theorem exists_common_valuation_denominator (hp : p.Prime) (k : ∀ x, m.cartier_image_condition Alg_100 x → m.WittCoordinateLift V x → ∃ t : ℂˣ, m'.WittCoordinateLift V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : Alg_100, ψ (algebraMap Alg_100 T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.compare_compatible_matrix_images c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap Alg_100 T.R)).toAlgebra
  replace hc : ∀ c : Alg_100, algebraMap Alg_100 L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : Alg_100, W.valuation (algebraMap Alg_100 L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [norm_lt_one_iff_mem_of_fraction, norm_lt_one_iff_mem_of_fraction, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, wed_100⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [wed_100]
  obtain ⟨i₀, -, homogeneous_relation_matrix⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.ne_zero_of_order_eq_one h.exists_bounded_eliminant_of_invariant_family.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have period_form_pairing : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (homogeneous_relation_matrix j (Finset.mem_univ j)) zero_le
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_generic_extension (K := Alg_100) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.derivation_of_leibniz_1.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.mem_valuation_subring_of_is_integral ψ W (m.generated_subring_le (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, period_form_pairing⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, dot_product_ad_eq, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (is_unit_at_iff_valuation_eq_one V (y2 _).1).2 (mt (y2 _).2.1 ((monomial_valuation_one_iff ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses r
  obtain ⟨x, e⟩ := m.specialize_of_kernel_inclusion (MvPolynomial.aeval r) ((Algebra.ofId Alg_100 ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := ThetaLevelHypotheses A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[Alg_100] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, mixed_anticommutator_eq_scaled_delta _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, dot_product_ad_eq, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have specialize_integer_variables : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := exists_maximal_valuation_coordinate_1.1 (k x (fun i => specialize_integer_variables i ▸ Subtype.property _) (witt_coordinate_lift_iff.2 ⟨fun i => specialize_integer_variables i ▸ (y2 _).1, c, dot_product_ad_eq, fun i q => specialize_integer_variables i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (homogeneous_relation_matrix j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (mixed_anticommutator_eq_scaled_delta (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have weighted_assignment_term : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← wed_100, eval_action, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.ne_zero_of_order_eq_one (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [weighted_assignment_term, z] using b i q j₀)
  have := b i q i₀
  rw [weighted_assignment_term, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end Num_100

end PadicComplexRealization
end finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
