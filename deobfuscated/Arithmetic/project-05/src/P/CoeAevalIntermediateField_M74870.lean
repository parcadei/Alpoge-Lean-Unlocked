module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open Polynomial IntermediateField

namespace IntermediateFieldAdjoin_1

theorem exists_common_denominator_presentation {P K Φ : Type} [CommRing P] [Field K] (i : P →+* K) (θ : K) (W : P[X])
    (hW : ∀ e : P[X], e.eval₂ i θ = 0 ↔ W ∣ e) {dl : P} (hdl : i dl ≠ 0) {el : Φ → P[X]} {f : Φ → K}
    (hf : ∀ φ, i dl * f φ = (el φ).eval₂ i θ) :
    ∃ (A : Type) (_ : CommRing A) (ι : A →+* K) (c : P →+* A) (x : Φ → A), Function.Injective ι ∧
      (∀ p, ι (c p) = i p) ∧ (∀ φ, ι (x φ) = f φ) ∧ ∀ (S : Type) [CommRing S] (i' : P →+* S) (θ' : S) (v : Φ → S),
        IsUnit (i' dl) → W.eval₂ i' θ' = 0 → (∀ φ, i' dl * v φ = (el φ).eval₂ i' θ') →
        ∃ ρ : A →+* S, (∀ p, ρ (c p) = i' p) ∧ ∀ φ, ρ (x φ) = v φ := by
  have key : ∀ (S : Type) [CommRing S] (i' : P →+* S) (θ' : S) (v : Φ → S), IsUnit (i' dl) → W.eval₂ i' θ' = 0 →
      (∀ φ, i' dl * v φ = (el φ).eval₂ i' θ') → ∃ ρ : Localization.Away (AdjoinRoot.of W dl) →+* S,
        (∀ e, ρ (algebraMap (AdjoinRoot W) _ (AdjoinRoot.mk W e)) = e.eval₂ i' θ') ∧
        ∀ φ, ρ (algebraMap (AdjoinRoot W) _ (AdjoinRoot.mk W (el φ)) *
          IsLocalization.Away.invSelf (AdjoinRoot.of W dl)) = v φ := by
    intro S _ i' θ' v h₁ h₂ h₃
    have hu : IsUnit (AdjoinRoot.lift i' θ' h₂ (AdjoinRoot.of W dl)) := by rwa [AdjoinRoot.lift_of]
    refine ⟨IsLocalization.Away.lift _ hu, fun e => by rw [IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk], fun φ => ?_⟩
    have := congrArg (IsLocalization.Away.lift (S := Localization.Away (AdjoinRoot.of W dl)) _ hu)
      (IsLocalization.Away.mul_invSelf (AdjoinRoot.of W dl))
    rw [map_mul, map_one, IsLocalization.Away.lift_eq, AdjoinRoot.lift_of] at this
    rw [map_mul, IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk, ← h₃, mul_right_comm, this, one_mul]
  obtain ⟨ι, h₁, h₂⟩ := key K i θ f hdl.isUnit ((hW W).2 dvd_rfl) hf
  refine ⟨_, inferInstance, ι, (algebraMap (AdjoinRoot W) _).comp (AdjoinRoot.of W), _,
    (injective_iff_map_eq_zero ι).2 fun z hz => ?_, fun p => (h₁ (C p)).trans (eval₂_C _ _), h₂,
    fun S _ i' θ' v a₁ a₂ a₃ => (key S i' θ' v a₁ a₂ a₃).imp fun ρ h => ⟨fun p => (h.1 (C p)).trans (eval₂_C _ _), h.2⟩⟩
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.of W dl)) z
  obtain ⟨e, rfl⟩ := AdjoinRoot.mk_surjective a
  have h0 := congrArg ι h
  rw [map_mul, hz, zero_mul, h₁] at h0
  rw [AdjoinRoot.mk_eq_zero.2 ((hW e).1 h0.symm), map_zero] at h
  exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 h

variable {s : ℕ}

theorem injective_algebra_map_coordinate_family : Function.Injective (restrict_derivation_to_int (s := s)) := fun a b h =>
  IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s) ((algebraMap (extension_index_2 s) (integral_index_type s)).injective (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h))

theorem coe_aeval_intermediate_field (y : integral_coordinate_family_1 s) (q : (integral_parameter_space s)[X]) : ((aeval y q : integral_coordinate_family_1 s) : integral_index_type s) = aeval (y : integral_index_type s) q :=
  (aeval_algHom_apply (integralClosure (integral_parameter_space s) (integral_index_type s)).val y q).symm

theorem minpoly_fraction_field_eq_map (y : integral_coordinate_family_1 s) :
    minpoly (extension_index_2 s) (y : integral_index_type s) = (minpoly (integral_parameter_space s) y).map (algebraMap (integral_parameter_space s) (extension_index_2 s)) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) y.2]
  exact congrArg _ (minpoly.algebraMap_eq Subtype.val_injective y)

theorem integral_minpoly_dvd {y : integral_coordinate_family_1 s} {q : (integral_parameter_space s)[X]} (h : aeval y q = 0) : minpoly (integral_parameter_space s) y ∣ q := by
  refine (map_dvd_map _ (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s))
    (minpoly.monic (integralClosure.isIntegral y))).1 ?_
  rw [← minpoly_fraction_field_eq_map]
  exact minpoly.dvd _ _ (by rw [aeval_map_algebraMap, ← coe_aeval_intermediate_field, h]; rfl)

theorem exists_resultant_bezout_coeffs {y : integral_coordinate_family_1 s} {ν : integral_parameter_space s}
    (h : ∃ e : (integral_parameter_space s)[X], aeval y (minpoly (integral_parameter_space s) y).derivative * aeval y e = restrict_derivation_to_int (ν ^ 2)) :
    ∃ e q : (integral_parameter_space s)[X], q * minpoly (integral_parameter_space s) y + e * (minpoly (integral_parameter_space s) y).derivative = C (ν ^ 2) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, hq⟩ := integral_minpoly_dvd (y := y) (q := C (ν ^ 2) - (minpoly (integral_parameter_space s) y).derivative * e)
    (by rw [map_sub, map_mul, aeval_C, he, sub_self])
  exact ⟨e, q, by linear_combination -hq⟩

theorem local_implicit_function_estimate (hR : intermediate_field_integrality_condition) (Θ : integral_coordinate_family_1 s) (e : (integral_parameter_space s)[X]) (χ : integral_coordinate_family_1 s →+* ℂ) {c : ℂ}
    (hc : ((minpoly (integral_parameter_space s) (aeval Θ e)).map (χ.comp restrict_derivation_to_int)).IsRoot c) :
    ∃ ϑ, ((minpoly (integral_parameter_space s) Θ).map (χ.comp restrict_derivation_to_int)).IsRoot ϑ ∧ c = e.eval₂ (χ.comp restrict_derivation_to_int) ϑ := by
  obtain ⟨w, hw, rfl⟩ := hR s ((minpoly (integral_parameter_space s) (aeval Θ e)).map restrict_derivation_to_int) χ c
    ((minpoly.monic (integralClosure.isIntegral _)).map _) (by rwa [Polynomial.map_map])
  rw [IsRoot, eval_map, ← aeval_def] at hw
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := extension_index_2 s) (x := (w : integral_index_type s))
    (Algebra.IsAlgebraic.isAlgebraic ((aeval Θ e : integral_coordinate_family_1 s) : integral_index_type s))
    (by rw [minpoly_fraction_field_eq_map, aeval_map_algebraMap, ← coe_aeval_intermediate_field, hw]; rfl)
  obtain ⟨scale_eq_1, h_ne_zero_973⟩ : ∃ scale_eq_1 : integral_coordinate_family_1 s, (scale_eq_1 : integral_index_type s) = τ Θ :=
    ⟨⟨τ Θ, IsIntegral.map (τ.restrictScalars (integral_parameter_space s)).toAlgHom Θ.2⟩, rfl⟩
  have conj : ∀ q : (integral_parameter_space s)[X], ((aeval scale_eq_1 q : integral_coordinate_family_1 s) : integral_index_type s) = τ (aeval Θ q : integral_coordinate_family_1 s) := fun q => by
    rw [coe_aeval_intermediate_field, coe_aeval_intermediate_field, h_ne_zero_973]
    exact aeval_algHom_apply (τ.restrictScalars (integral_parameter_space s)) _ q
  have ev : ∀ q : (integral_parameter_space s)[X], q.eval₂ (χ.comp restrict_derivation_to_int) (χ scale_eq_1) = χ (aeval scale_eq_1 q) := fun q => by
    rw [aeval_def, hom_eval₂]
  refine ⟨χ scale_eq_1, ?_, by rw [ev, Subtype.ext ((conj e).trans hτ)]⟩
  have : aeval scale_eq_1 (minpoly (integral_parameter_space s) Θ) = 0 := Subtype.ext (by rw [conj, minpoly.aeval]; exact map_zero τ)
  rw [IsRoot, eval_map, ev, this, map_zero]

theorem arithmetic_point_prod (hH : arithmetic_point_stability) {X c : ℕ} (hX : 2 ≤ X) {ι : Type} (t : Finset ι) {y : ι → integral_coordinate_family_1 s}
    (h : ∀ i, arithmetic_point_condition X c (y i)) : arithmetic_point_condition X (t.card * c) (∏ i ∈ t, y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact fun χ r _ _ => by simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hH s X _ _ _ _ hX).2.2.2.1 (h a) ih
end IntermediateFieldAdjoin_1
open IntermediateFieldAdjoin_1

def nested_growth_majorant (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  let b₁ := b + 2 * (b * b + b) + b * (2 * (b * b + b))
  let b₂ := G b₁ + b₁
  (b + 1) * ((b + 1) * (b₂ + b * G b₂))

theorem minpoly_bound_of_majorant (hH : arithmetic_point_stability) (hR : intermediate_field_integrality_condition) (hC : integral_extension_condition_8) (hM : integral_extension_condition_61) {G G' : ℕ → ℕ}
    (hG : integral_growth_condition G) (hG' : ∀ b, nested_growth_majorant G b ≤ G' b) : field_extension_growth_condition_2 G' := by
  classical
  intro X b s Φ _ Θ f hX hs hΦ hΘ exists_weighted_homogeneous_monic_relation hf
  have hn := hG' b
  simp only [nested_growth_majorant] at hn
  generalize G' b = n at hn ⊢
  have int : IsIntegral (extension_index_2 s) (Θ : integral_index_type s) := Algebra.IsIntegral.isIntegral _
  have fin := adjoin.finiteDimensional int
  have rk : Module.finrank (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ≤ b := by
    rw [adjoin.finrank int, minpoly_fraction_field_eq_map]
    exact natDegree_map_le.trans exists_weighted_homogeneous_monic_relation
  have mono : ∀ {a a' : ℕ} {y : integral_coordinate_family_1 s}, arithmetic_point_condition X a y → a ≤ a' → arithmetic_point_condition X a' y := fun {a a' y} => (hH s X a a' y y hX).1
  have mul : ∀ {a a' : ℕ} {y y' : integral_coordinate_family_1 s}, arithmetic_point_condition X a y → arithmetic_point_condition X a' y' → arithmetic_point_condition X (a + a') (y * y') :=
    fun {a a' y y'} => (hH s X a a' y y' hX).2.2.2.1
  have h_loc_17603 : ∀ {a : ℕ} {P : integral_parameter_space s}, projective_point_field_condition X a P → arithmetic_point_condition X a (restrict_derivation_to_int P) := fun {a P} => (hH s X a a 0 0 hX).2.2.2.2.1 P
  have cont_diff_at_smul_fderiv_apply : ∀ {a : ℕ} {P : integral_parameter_space s}, projective_point_field_condition X a P → a ≤ n → projective_point_field_condition X n P := fun h ha =>
    ⟨h.1.trans ha, h.2.trans (Nat.pow_le_pow_right (by omega) ha)⟩
  have prime_ideal_criterion_of_residue_generator : ∀ {a : ℕ} {q : (integral_parameter_space s)[X]}, bounded_integral_polynomial X a q → a ≤ n → bounded_integral_polynomial X n q := fun h ha =>
    ⟨h.1.trans ha, fun k => cont_diff_at_smul_fderiv_apply (h.2 k) ha⟩
  have base : ∀ P : integral_parameter_space s, ((restrict_derivation_to_int P : integral_coordinate_family_1 s) : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ := fun P =>
    (algebraMap (integral_parameter_space s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ P).2
  choose y z multiindex_coefficient finite_type_countable_fibre_relations hy hz z0 hyz using hf
  choose P z' h_arg_2243 hP P0 hP' hz' using fun φ => (hM X b b s _ (z φ) (finite_type_countable_fibre_relations φ) hX rk (hz φ)).2.2.2
  generalize 2 * (b * b + b) = c at hn hP' hz'
  have prod : ∀ {a : ℕ} (t : Finset Φ) {Q : Φ → integral_parameter_space s}, (∀ φ, arithmetic_point_condition X a (restrict_derivation_to_int (Q φ))) →
      arithmetic_point_condition X (b * a) (restrict_derivation_to_int (∏ φ ∈ t, Q φ)) := fun t Q h => by
    rw [map_prod]
    exact mono (arithmetic_point_prod hH hX t h) (Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans hΦ))
  have hY := fun φ => mul (mul (hy φ) (hz' φ)) (prod (Finset.univ.erase φ) hP')
  have h_mem_2325 : ∀ φ, ((y φ * z' φ * restrict_derivation_to_int (∏ ψ ∈ Finset.univ.erase φ, P ψ) : integral_coordinate_family_1 s) : integral_index_type s) ∈
    (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ := fun φ => mul_mem (mul_mem (multiindex_coefficient φ) (h_arg_2243 φ)) (base _)
  have h_le_7967 := mono (prod Finset.univ hP') (Nat.le_add_left _ (b + c))
  have l₁ : b ≤ b + c + b * c := by omega
  generalize b + c + b * c = b₁ at hn hY h_le_7967 l₁
  obtain ⟨ν, h_loc_2383, νs, h_loc_21342, hν⟩ := hG X b₁ s Θ hX (hs.trans l₁) (mono hΘ l₁) (exists_weighted_homogeneous_monic_relation.trans l₁)
  choose el exists_separating_polynomial_data h_le_2620 using fun φ => hν _ (h_mem_2325 φ) (hY φ)
  have hw : ∀ φ, arithmetic_point_condition X (G b₁ + b₁) (aeval Θ (el φ)) := fun φ => h_le_2620 φ ▸ mul (h_loc_17603 νs) (hY φ)
  have transport_cartan_weight : ∀ φ, ((aeval Θ (el φ) : integral_coordinate_family_1 s) : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ := fun φ =>
    h_le_2620 φ ▸ mul_mem (base ν) (h_mem_2325 φ)
  have hdl : arithmetic_point_condition X (G b₁ + b₁) (restrict_derivation_to_int (ν * ∏ φ, P φ)) := by
    rw [map_mul]
    exact mul (h_loc_17603 νs) h_le_7967
  have l₂ : b ≤ G b₁ + b₁ ∧ G b₁ ≤ G b₁ + b₁ := by omega
  generalize G b₁ + b₁ = b₂ at hn hw hdl l₂
  have monodromy_sup := fun φ => hM X b₂ b s _ _ (transport_cartan_weight φ) hX rk (hw φ)
  choose μ mu_ne_zero μs h_arg_7181 _ using fun φ => hG X b₂ s _ hX (hs.trans l₂.1) (hw φ) ((monodromy_sup φ).2.1.trans l₂.1)
  have hδ : arithmetic_point_condition X (b₂ + b * G b₂) (restrict_derivation_to_int (ν * (∏ φ, P φ) * ∏ φ, μ φ)) := by
    rw [map_mul]
    exact mul hdl (prod _ fun φ => h_loc_17603 (μs φ))
  have l₃ : b₂ ≤ b₂ + b * G b₂ := Nat.le_add_right _ _
  generalize b₂ + b * G b₂ = b₃ at hn hδ l₃
  have n₁ : b₃ + s * b₃ ≤ n := le_trans (by nlinarith [Nat.mul_le_mul_right b₃ hs, Nat.zero_le (b * (b * b₃))]) hn
  have n₂ : ∀ a ≤ b₃, (s + 1) * (b * a + b) ≤ n := fun a ha => le_trans (Nat.mul_le_mul (by omega)
    (by nlinarith [Nat.mul_le_mul_left b ha, l₂.1.trans l₃])) hn
  have h_ne_zero_985 : ν * ∏ φ, P φ ≠ 0 := mul_ne_zero h_loc_2383 (Finset.prod_ne_zero_iff.2 fun φ _ => P0 φ (z0 φ))
  have rel : ∀ φ, ((restrict_derivation_to_int (ν * ∏ φ, P φ) : integral_coordinate_family_1 s) : integral_index_type s) * (f φ : integral_index_type s) = (aeval Θ (el φ) : integral_coordinate_family_1 s) :=
    fun φ => by
      rw [← h_le_2620, ← Finset.mul_prod_erase _ P (Finset.mem_univ φ), map_mul, map_mul, hP]
      simp only [MulMemClass.coe_mul]
      rw [← hyz]
      ring
  have ev : ∀ e : (integral_parameter_space s)[X], ((e.eval₂ (algebraMap (integral_parameter_space s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯)
      (AdjoinSimple.gen (extension_index_2 s) (Θ : integral_index_type s)) : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) : integral_index_type s) =
      (aeval Θ e : integral_coordinate_family_1 s) := fun e => by
    rw [coe_aeval_intermediate_field]
    exact hom_eval₂ e _ (algebraMap (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ (integral_index_type s)) _
  obtain ⟨A, _, ι, c', x, inj, h₁, h₂, h₃⟩ := exists_common_denominator_presentation (algebraMap (integral_parameter_space s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯)
    (AdjoinSimple.gen (extension_index_2 s) (Θ : integral_index_type s)) (minpoly (integral_parameter_space s) Θ)
    (fun e => ⟨fun h => integral_minpoly_dvd (Subtype.ext (by rw [← ev, h]; rfl)), fun ⟨q, hq⟩ => Subtype.ext (by
      rw [ev, hq, map_mul, minpoly.aeval, zero_mul]; rfl)⟩)
    (dl := ν * ∏ φ, P φ) (fun h => h_ne_zero_985 (injective_algebra_map_coordinate_family (Subtype.ext ((congrArg Subtype.val h).trans
      (by rw [map_zero]; rfl))))) (el := el) (f := f) fun φ => Subtype.ext ((rel φ).trans (ev _).symm)
  refine ⟨{
    dl := ν * ∏ φ, P φ
    δ := ν * (∏ φ, P φ) * ∏ φ, μ φ
    el := el
    small := ⟨cont_diff_at_smul_fderiv_apply (hC X _ s _ hX (mono hdl l₃)).2.2 n₁, cont_diff_at_smul_fderiv_apply (hC X _ s _ hX hδ).2.2 n₁,
      prime_ideal_criterion_of_residue_generator (hM X b b s _ Θ (mem_adjoin_simple_self _ _) hX rk hΘ).1 (n₂ b (l₂.1.trans l₃)),
      fun φ => ⟨prime_ideal_criterion_of_residue_generator (exists_separating_polynomial_data φ) (by omega), prime_ideal_criterion_of_residue_generator (monodromy_sup φ).1 (n₂ b₂ l₃)⟩⟩
    ne := ⟨mul_ne_zero h_ne_zero_985 (Finset.prod_ne_zero_iff.2 fun φ _ => mu_ne_zero φ), dvd_mul_right _ _⟩
    rel := rel
    A := A
    ι := ι
    inj := inj
    T := fun i => c' (MvPolynomial.X i)
    x := x
    lift := ⟨fun i => h₁ _, h₂⟩
    spec := fun S _ T ϑ v a₁ a₂ a₃ => ⟨?_, fun φ => ?_, (h₃ S _ ϑ v a₁ a₂ a₃).imp fun ρ h =>
      ⟨fun i => (h.1 _).trans (MvPolynomial.aeval_X T i), h.2⟩⟩
    sep := fun χ hχ φ => ⟨?_, fun c hc => local_implicit_function_estimate hR Θ _ χ hc⟩ }⟩
  · obtain ⟨e, q, h⟩ := exists_resultant_bezout_coeffs h_loc_21342
    have := congrArg (eval₂ (MvPolynomial.aeval T).toRingHom ϑ) h
    rw [eval₂_add, eval₂_mul, eval₂_mul, a₂, mul_zero, zero_add, eval₂_C, map_pow] at this
    rw [map_mul] at a₁
    exact isUnit_of_mul_isUnit_right (this ▸ (isUnit_of_mul_isUnit_left a₁).pow 2)
  · obtain ⟨q, hq⟩ := integral_minpoly_dvd (y := Θ) (q := (minpoly (integral_parameter_space s) (aeval Θ (el φ))).comp (el φ))
      (by rw [aeval_comp, minpoly.aeval])
    rw [← eval₂_comp, hq, eval₂_mul, a₂, zero_mul]
  · obtain ⟨e, q, h⟩ := exists_resultant_bezout_coeffs (h_arg_7181 φ)
    have h0 : χ.comp restrict_derivation_to_int (μ φ ^ 2) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (ne_zero_of_dvd_ne_zero hχ
        (map_dvd (χ.comp restrict_derivation_to_int) ((Finset.dvd_prod_of_mem μ (Finset.mem_univ φ)).mul_left _)))
    have := congrArg (Polynomial.map (χ.comp restrict_derivation_to_int)) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at this
    refine ⟨C (χ.comp restrict_derivation_to_int (μ φ ^ 2))⁻¹ * q.map (χ.comp restrict_derivation_to_int), C (χ.comp restrict_derivation_to_int (μ φ ^ 2))⁻¹ * e.map (χ.comp restrict_derivation_to_int), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ h0, C_1]

theorem adjoined_intermediate_field_property : intermediate_field_bound_16 := by
  rintro _ hH _ _ _ hR hC hM ⟨G, hG⟩
  exact ⟨nested_growth_majorant (partialSups G), fun G' _ h =>
    minpoly_bound_of_majorant hH hR hC hM (hG _ (partialSups G).monotone (le_partialSups G)) h⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
