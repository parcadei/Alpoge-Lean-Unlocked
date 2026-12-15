import P.ValuationNeighborhoodCondition_M17130
import P.ExistsSimultaneousValuationWitness_M02833

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology

theorem prime_fraction_field_image_criterion {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : scalar_extension_condition_1.IsFractionFieldImage K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (matrices_over_subring : IntermediateField K L)
    [FiniteDimensional K matrices_over_subring] (hO : scalar_extension_condition_1.Over j π O) (h_loc_12522 : scalar_extension_condition_1.Over j π O') :
    ∃ ι : matrices_over_subring →ₐ[K] L, ∀ a : matrices_over_subring, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.scaled_ball_mean_le_integral hF hπ hn hq
  have d' := h_loc_12522.scaled_ball_mean_le_integral hF hπ hn hq
  by_contra hn
  have : ∀ ι : matrices_over_subring →ₐ[K] L, ∃ s : matrices_over_subring, (∀ σ : matrices_over_subring →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : matrices_over_subring, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : matrices_over_subring, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.exi_108 ι).valuation_le_one_of_comparable (d'.exi_108 matrices_over_subring.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := exists_shift_inverse_valuation (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact valuation_nat_le_one _ m)
    have e : (((a - m)⁻¹ : matrices_over_subring) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (valuation_nat_le_one _ m))
  choose s s1 s2 mul_vec_eq_zero_of_det_ne_zero using this
  let x : matrices_over_subring := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := mem_of_minpoly_coeff_mem (K := K) O' fun i =>
    hO.sta_101 hF hπ h_loc_12522 (etale_eval_mem_minimal_prime O.toSubring (fun g => by
      have l : O.valuation (scalar_extension_condition_1.derivation_residue_set matrices_over_subring g x) < 1 := by
        simp only [x, map_prod]; exact prod_lt_one_of_factor_lt_one (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have exists_square_decomposition_of_quartic := d.pow_le_span_bounded_monomials (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ exists_square_decomposition_of_quartic zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => mul_vec_eq_zero_of_det_ne_zero i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.localized_indicator_weight_sub_eq] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem exists_first_variable_division {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r, x = X 0 * q + rename Fin.succ r := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, r, rfl⟩ := hp
    obtain ⟨q', r', rfl⟩ := hp'
    exact ⟨q + q', r + r', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨q, r, rfl⟩ := hp
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨X 0 * q + rename Fin.succ r, 0, by rw [map_zero]; ring⟩
    · exact ⟨q * X i.succ, r * X i, by rw [map_mul, rename_X]; ring⟩
theorem exists_coeff_not_dvd {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev transfer_of_algebraic_independent_images (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def derivation_coordinate_eq_sum (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (transfer_of_algebraic_independent_images L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (transfer_of_algebraic_independent_images L) →ₐ[transfer_of_algebraic_independent_images L] L).toRingHom
abbrev coordinate_field (T : Fin (n + 1) → L) : IntermediateField (transfer_of_algebraic_independent_images L) L := IntermediateField.adjoin (transfer_of_algebraic_independent_images L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem scalar_extension_coordinate_derivation (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (X 0) O) :
    scalar_extension_condition_1.Over (derivation_coordinate_eq_sum T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    mem_atlas_of_linear_generators ((independent_coordinate_valuation hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : transfer_of_algebraic_independent_images L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact root_mem_valuation_subring_of_monic O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have eval_ring_hom : ∀ i, derivation_coordinate_eq_sum T (X i) = T i := fun i => by simp [derivation_coordinate_eq_sum]
  have hm : ∀ x, derivation_coordinate_eq_sum T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [derivation_coordinate_eq_sum] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, eval_ring_hom]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (derivation_coordinate_eq_sum T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, eval_ring_hom]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := exists_first_variable_division x
  have l' : O.valuation (derivation_coordinate_eq_sum T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (transfer_of_algebraic_independent_images L) →+* O :=
    ((derivation_coordinate_eq_sum T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (transfer_of_algebraic_independent_images L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (exists_coeff_not_dvd ((h _).2.1 ?_))
  have e : derivation_coordinate_eq_sum T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (transfer_of_algebraic_independent_images L)) c)) = eval_int_mv_polynomial T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (transfer_of_algebraic_independent_images L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem coordinate_field_is_fraction_field_image (hT : AlgebraicIndependent ℚ T) : scalar_extension_condition_1.IsFractionFieldImage (coordinate_field T) (derivation_coordinate_eq_sum T) := by
  have hj : Function.Injective (derivation_coordinate_eq_sum T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨derivation_coordinate_eq_sum T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (derivation_coordinate_eq_sum T)).symm))
theorem generated_field_le_of_mem {b : L} (h : b ∈ matrix_submodule T) : b ∈ coordinate_field T :=
  (IntermediateField.adjoin_le_iff (T := (coordinate_field T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (transfer_of_algebraic_independent_images L) (Set.range T) hx) h
theorem algebraic_map_of_fixes_generators (σ : L ≃ₐ[matrix_submodule T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem evaluation_preserves_extension {O : ValuationSubring L} (h : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (X 0) O) (σ : L ≃ₐ[matrix_submodule T] L) :
    scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (X 0) (exi_101 O σ) := fun x => by
  have e : σ (eval_int_mv_polynomial T x) = eval_int_mv_polynomial T x := σ.commutes ⟨_, aeval_mem_of_integral_coeffs _ (mem_matrix_submodule T) x⟩
  have m : ∀ y, y ∈ exi_101 O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem addition_formula_derivatives [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (matrix_submodule T) L)
    [FiniteDimensional (matrix_submodule T) E] {O : ValuationSubring L} (hO : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (X 0) O) (σ : L ≃ₐ[matrix_submodule T] L) :
    ∃ d : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[matrix_submodule T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (coordinate_field T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := matrix_submodule T) x)
    let f : matrix_submodule T →+* coordinate_field T := (algebraMap (matrix_submodule T) L).codRestrict (coordinate_field T) fun b => generated_field_le_of_mem b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (matrix_submodule T) E
  let S : Set L := Set.range fun p : (E →ₐ[matrix_submodule T] L) × Fin (Module.finrank (matrix_submodule T) E) => p.1 (b p.2)
  have : FiniteDimensional (coordinate_field T) (IntermediateField.adjoin (coordinate_field T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[matrix_submodule T] L) a, ι a ∈ IntermediateField.adjoin (coordinate_field T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (coordinate_field T) S).algebraMap_mem ⟨_, generated_field_le_of_mem (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := prime_fraction_field_image_criterion (coordinate_field_is_fraction_field_image hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (coordinate_field T) S) (scalar_extension_coordinate_derivation hT.1 (evaluation_preserves_extension hO σ)) (scalar_extension_coordinate_derivation hT.1 hO)
  obtain ⟨g₀, hg⟩ := exists_automorphism_extending_embedding _ ι₁
  let σ₀ : L ≃ₐ[matrix_submodule T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, generated_field_le_of_mem x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (coordinate_field T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem exists_valuation_extension_adjoin : valuation_extension_neighborhood_hypothesis := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[matrix_submodule T] L) → (E →ₐ[matrix_submodule T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[matrix_submodule T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = exists_residue_specialization E σ ∧ ι' = exists_residue_specialization E σ'
  have auxiliary_polynomial_substitution_1 : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[matrix_submodule T] L) → (E →ₐ[matrix_submodule T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := exists_automorphism_extending_embedding E ι
    have e₁ : ι = exists_residue_specialization E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, adjoin_bound_of_polynomial_relation, h_loc_18743⟩ := addition_formula_derivatives hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), h_loc_18743, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (algebraic_map_of_fixes_generators _ (algebraic_map_of_fixes_generators _ ha)), σ.apply_symm_apply, ← adjoin_bound_of_polynomial_relation a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, adjoin_bound_of_polynomial_relation a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, reindex_cast_complex, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, reindex_cast_complex ι₀⟩
  · rw [← AlgHom.card (matrix_submodule T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, group_action_of_lie_data, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ group_action_of_lie_data]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, group_action_of_lie_data, reindex_cast_complex, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) group_action_of_lie_data]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (auxiliary_polynomial_substitution_1 _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (reindex_cast_complex ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (reindex_cast_complex ι₀ a).symm, auxiliary_polynomial_substitution_1 _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
