import P.ExistsPreimageOfAlgebraic_M84228
import P.NumberFieldValuationHypothesisHolds_M39056
import P.NonarchimedeanNormAddLe_M73002
import P.WittLiftSubtractionCompatibility_M59692

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace ramification_subgroup_condition
open NumberField ExplicitBounds_1.torsion_conjecture

variable {p : ℕ} [Fact p.Prime]

section Ring
variable {E : Type} [Field E] (e : E →+* PadicAlgCl p)

def extended_valuation_subring : ValuationSubring E where
  carrier := {a | ‖e a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    rcases le_total ‖e a‖ 1 with h | h
    · exact Or.inl h
    · right
      show ‖e a⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ h

theorem mem_extended_subring_iff_norm_le_one {a : E} : a ∈ extended_valuation_subring e ↔ ‖e a‖ ≤ 1 := Iff.rfl

theorem valuation_le_iff_div_mem {a b : E} : (extended_valuation_subring e).valuation a ≤ (extended_valuation_subring e).valuation b ↔ ‖e a‖ ≤ ‖e b‖ := by
  rw [ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) c.2
  · intro h
    by_cases hb : b = 0
    · subst hb
      refine ⟨0, ?_⟩
      simp only [map_zero, norm_zero, norm_le_zero_iff, map_eq_zero] at h
      simp [h]
    · refine ⟨⟨a / b, ?_⟩, div_mul_cancel₀ a hb⟩
      show ‖e (a / b)‖ ≤ 1
      rw [map_div₀, norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)

theorem valuation_subring_lt_one_iff {a : E} : (extended_valuation_subring e).valuation a < 1 ↔ ‖e a‖ < 1 := by
  rw [← not_le, ← not_le, ← map_one (extended_valuation_subring e).valuation, valuation_le_iff_div_mem, map_one, norm_one]

theorem valuation_eq_iff_norm_eq {a b : E} : (extended_valuation_subring e).valuation a = (extended_valuation_subring e).valuation b ↔ ‖e a‖ = ‖e b‖ := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_iff_div_mem, valuation_le_iff_div_mem]

theorem iterate_preserves_matrix_image {k : Type} [Field k] [Algebra k E] [Algebra.IsAlgebraic k E] (σ : E ≃ₐ[k] E)
    (a : E) : ∃ n : ℕ, 0 < n ∧ (σ ^ n) a = a := by
  classical
  have h0 : minpoly k a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have hmem : ∀ n : ℕ, (σ ^ n) a ∈ (minpoly k a).rootSet E := fun n => by
    rw [Polynomial.mem_rootSet]
    refine ⟨h0, ?_⟩
    rw [show (σ ^ n) a = (σ ^ n).toAlgHom a from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have : Finite ((minpoly k a).rootSet E) := ((minpoly k a).rootSet_finite E).to_subtype
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨(σ ^ n) a, hmem n⟩ :
    (minpoly k a).rootSet E))
  have h' : (σ ^ i) a = (σ ^ j) a := congrArg Subtype.val h
  have key : ∀ i j : ℕ, i < j → (σ ^ i) a = (σ ^ j) a → ∃ n : ℕ, 0 < n ∧ (σ ^ n) a = a := fun i j hij h =>
    ⟨j - i, by omega, (σ ^ i).injective (by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, h])⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt h'
  · exact key j i hlt h'.symm

theorem ramification_of_norm_congruence {k : Type} [Field k] [Algebra k E] [Algebra.IsAlgebraic k E] (σ : E ≃ₐ[k] E) (q : ℕ)
    (h : ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a - a ^ q)‖ < 1) : ramification_condition (extended_valuation_subring e) q σ := by
  have hO : ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a)‖ ≤ 1 := fun a ha => by
    have h2 : ‖e (a ^ q)‖ ≤ 1 := by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    calc ‖e (σ a)‖ = ‖e (σ a - a ^ q) + e (a ^ q)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ max ‖e (σ a - a ^ q)‖ ‖e (a ^ q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (h a ha).le h2
  have ten_101 : ∀ n : ℕ, ∀ a, ‖e a‖ ≤ 1 → ‖e ((σ ^ n) a)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hO a ha)
  refine ⟨fun a => ⟨hO a, fun ha => ?_⟩, fun a ha => (valuation_subring_lt_one_iff e).2 (h a ha)⟩
  obtain ⟨n, hn, hna⟩ := iterate_preserves_matrix_image σ a
  have := ten_101 (n - 1) (σ a) ha
  rwa [← AlgEquiv.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hna] at this

end Ring

section Frobenius
variable {E : Type} [Field E] [CharZero E]

instance ring_of_integers_smul_comm (F : Type) [Field F] [Algebra F E] :
    SMulCommClass (E ≃ₐ[F] E) (𝓞 F) (𝓞 E) :=
  ⟨fun g a x => RingOfIntegers.ext (by
    rw [Algebra.smul_def, Algebra.smul_def]
    change g (algebraMap F E a * x) = algebraMap F E a * g x
    rw [map_mul, g.commutes])⟩

theorem frobenius_bound_of_integral_bound [Algebra.IsAlgebraic ℚ E] (e : E →+* PadicAlgCl p) {F : Type} [Field F] [Algebra F E]
    (σ : E ≃ₐ[F] E) (q : ℕ) (h_loc_15541 : ∀ x : E, IsIntegral ℤ x → ‖e (σ x - x ^ q)‖ < 1) {a : E} (ha : ‖e a‖ ≤ 1) :
    ‖e (σ a - a ^ q)‖ < 1 := by
  have hai : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let M := IntermediateField.adjoin ℚ ({a} : Set E)
  have : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional hai
  have : NumberField M := ⟨⟩
  let ι : M →+* PadicAlgCl p := e.comp (algebraMap M E)
  obtain ⟨N, D, hD, h_loc_9999⟩ := Place_1.exists_unit_denominator ι
    (z := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩) ha
  set n : E := ((N : M) : E)
  set d : E := ((D : M) : E)
  have hn : IsIntegral ℤ n := N.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ M E)
  have hd : IsIntegral ℤ d := D.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ M E)
  have eventually_det_norm_controls_sum : a * d = n := congrArg Subtype.val h_loc_9999
  have hdn : ‖e d‖ = 1 := hD
  have has_matrix_derivative_at_ratio : d ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hdn; exact zero_ne_one hdn
  have hnn : ‖e n‖ ≤ 1 := norm_le_one_of_integral_2 (hn.map e.toIntAlgHom)
  have h1 := h_loc_15541 n hn
  have h2 := h_loc_15541 d hd
  have hdi_100 : ‖e (d ^ q)‖ = 1 := by rw [map_pow, norm_pow, hdn, one_pow]
  have h_loc_6959 : ‖e (σ d)‖ = 1 := by
    rw [← hdi_100]
    refine Place_1.norm_eq_of_sub_lt_2 ?_
    rw [hdi_100, ← map_sub, ← neg_sub, map_neg, norm_neg]
    exact h2
  have h_le_6533 : σ d ≠ 0 := (map_ne_zero _).2 has_matrix_derivative_at_ratio
  have key : σ a - a ^ q = ((σ n - n ^ q) * d ^ q - n ^ q * (σ d - d ^ q)) / (σ d * d ^ q) := by
    have ha' : a = n / d := by rw [← eventually_det_norm_controls_sum, mul_div_cancel_right₀ _ has_matrix_derivative_at_ratio]
    rw [ha', map_div₀, div_pow, div_sub_div _ _ h_le_6533 (pow_ne_zero q has_matrix_derivative_at_ratio)]
    congr 1
    ring
  rw [key, map_div₀, norm_div, map_mul, norm_mul, h_loc_6959, hdi_100, mul_one, div_one, map_sub]
  refine Place_1.norm_sub_lt_of_lt ?_ ?_
  · rw [map_mul, norm_mul, hdi_100, mul_one]
    exact h1
  · rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hnn)
      (norm_nonneg _) h2

theorem galois_invariant_integers (F : Type) [Field F] [Algebra F E] [IsGalois F E] :
    Algebra.IsInvariant (𝓞 F) (𝓞 E) (E ≃ₐ[F] E) := ⟨fun x hx => by
  have h1 : (x : E) ∈ (⊥ : IntermediateField F E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap F E).toIntAlgHom (algebraMap F E).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap F E q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_frobenius_lift (F : Type) [Field F] [NumberField F] [Algebra F E] [IsAlgClosure F E]
    (e : E →+* PadicAlgCl p) : ∃ (σ : E ≃ₐ[F] E) (q : ℕ), 2 ≤ q ∧ ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a - a ^ q)‖ < 1 := by
  classical
  have : IsGalois F E := IsAlgClosure.isGalois F E
  have := galois_invariant_integers (E := E) F
  let _ : TopologicalSpace (𝓞 E) := ⊥
  have : DiscreteTopology (𝓞 E) := ⟨rfl⟩
  have : ContinuousSMul (E ≃ₐ[F] E) (𝓞 E) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (x : E) using 2
    ext g
    exact RingOfIntegers.ext_iff
  have hint : Algebra.IsIntegral (𝓞 F) (𝓞 E) :=
    Algebra.IsInvariant.isIntegral_of_profinite (G := E ≃ₐ[F] E)
  let f : 𝓞 E →+* extended_valuation_subring e := (algebraMap (𝓞 E) E).codRestrict (extended_valuation_subring e) fun x =>
    norm_le_one_of_integral_2 (x.isIntegral_coe.map e.toIntAlgHom)
  let Q : Ideal (𝓞 E) := (IsLocalRing.maximalIdeal (extended_valuation_subring e)).comap f
  have hQ : ∀ x : 𝓞 E, x ∈ Q ↔ ‖e x‖ < 1 := fun x => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
    exact valuation_subring_lt_one_iff e
  let P : Ideal (𝓞 F) := Q.under (𝓞 F)
  have hpP : (p : 𝓞 F) ∈ P := by
    show algebraMap (𝓞 F) (𝓞 E) p ∈ Q
    rw [map_natCast, hQ, show (((p : 𝓞 E)) : E) = p from map_natCast _ p, map_natCast,
      ProjectiveCoordinateCover.padic_norm_nat_cast_lt_one]
  have hP0 : P ≠ ⊥ := fun h => (Fact.out : p.Prime).ne_zero (by
    have := h ▸ hpP
    exact_mod_cast Ideal.mem_bot.1 this)
  have h_loc_542 : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have h_monic_31 : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (𝓞 F) (𝓞 E))
    (algebraMap_isIntegral_iff.2 hint) Q h_loc_542
  have : Finite (𝓞 F ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  letI := Ideal.Quotient.field P
  letI := Ideal.Quotient.field Q
  obtain ⟨p', hc⟩ := CharP.exists (𝓞 F ⧸ P)
  cases nonempty_fintype (𝓞 F ⧸ P)
  obtain ⟨n, hp', hn⟩ := FiniteField.card (𝓞 F ⧸ P) p'
  have := CharP.of_ringHom_of_ne_zero (algebraMap (𝓞 F ⧸ P) (𝓞 E ⧸ Q)) p' hp'.ne_zero
  have : ExpChar (𝓞 E ⧸ Q) p' := .prime hp'
  have : PerfectField (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.perfectField (𝓞 F ⧸ P)
  let l : (𝓞 E ⧸ Q) ≃ₐ[𝓞 F ⧸ P] 𝓞 E ⧸ Q :=
    { __ := iterateFrobeniusEquiv (𝓞 E ⧸ Q) p' n,
      commutes' r := by
        dsimp [iterateFrobenius_def]
        rw [← map_pow, ← hn, FiniteField.pow_card] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := E ≃ₐ[F] E) P Q l
  have hx1 : ∀ x : 𝓞 E, σ.1 • x - x ^ (p' ^ (n : ℕ)) ∈ Q := fun x => by
    rw [← Ideal.Quotient.eq]
    have := DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
    rw [Ideal.Quotient.stabilizerHom_apply, Subgroup.smul_def] at this
    rw [this, map_pow]
    exact iterateFrobeniusEquiv_apply (𝓞 E ⧸ Q) p' n _
  have hx2 : ∀ x : 𝓞 E, ((σ.1 • x - x ^ (p' ^ (n : ℕ)) : 𝓞 E) : E) = σ.1 (x : E) - (x : E) ^ (p' ^ (n : ℕ)) :=
    fun x => by push_cast; rfl
  have h_loc_15541 : ∀ x : E, IsIntegral ℤ x → ‖e (σ.1 x - x ^ (p' ^ (n : ℕ)))‖ < 1 := fun x hx => by
    convert (hQ _).1 (hx1 ⟨x, hx⟩) using 3
    exact (hx2 ⟨x, hx⟩).symm
  refine ⟨σ.1, p' ^ (n : ℕ), hp'.two_le.trans (Nat.le_self_pow n.ne_zero _), fun a ha => ?_⟩
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ F E
  exact frobenius_bound_of_integral_bound e σ.1 _ h_loc_15541 ha

end Frobenius

section Values

theorem exists_finite_uniformizer_power_range (K : padic_galois_group) [NumberField K] (eA : rational_alg_closure →+* PadicAlgCl p) :
    ∃ (π : rational_alg_closure) (N : ℕ), ∀ w ∈ K, (p : ℝ)⁻¹ ≤ ‖eA w‖ → ‖eA w‖ ≤ 1 → ∃ m < N, ‖eA w‖ = ‖eA π‖ ^ m := by
  let ι : K →+* PadicAlgCl p := eA.comp (algebraMap K rational_alg_closure)
  obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K (Place_1.height_one_prime ι)
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hc0 : 0 < ‖ι π‖ := norm_pos_iff.2 ((map_ne_zero ι).2 uniformizer_ne_zero_1)
  have hc1 : ‖ι π‖ ≤ 1 := (Place_1.prime_valuation_le_one_iff_norm_le_one ι).1 (by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num)
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hpn : ‖ι (p : K)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact ProjectiveCoordinateCover.norm_prime_padic_alg_closure
  have hc : ‖ι π‖ < 1 := by
    refine lt_of_le_of_ne hc1 fun h => ?_
    have := Place_1.norm_eq_uniformizer_pow ι hπ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : K) ≠ 0)
    rw [hpn, h, one_zpow] at this
    exact hp1.ne this
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp0 hc
  refine ⟨π, N, fun w hw hlo hhi => ?_⟩
  have h_loc_8439 : (⟨w, hw⟩ : K) ≠ 0 := fun h => by
    have : w = 0 := congrArg Subtype.val h
    rw [this, map_zero, norm_zero] at hlo
    exact absurd hlo (not_le.2 hp0)
  have hm := Place_1.norm_eq_uniformizer_pow ι hπ h_loc_8439
  set m := -WithZero.log ((Place_1.height_one_prime ι).valuation K ⟨w, hw⟩)
  change ‖eA w‖ = ‖ι π‖ ^ m at hm
  have hm0 : 0 ≤ m := by
    by_contra h
    have := one_lt_zpow_of_neg₀ hc0 hc (not_le.1 h)
    rw [← hm] at this
    exact absurd hhi (not_le.2 this)
  lift m to ℕ using hm0 with m' hm'
  rw [zpow_natCast] at hm
  refine ⟨m', ?_, hm⟩
  by_contra h
  have := pow_le_pow_of_le_one hc0.le hc.le (not_lt.1 h)
  rw [← hm] at this
  linarith

variable {k E : Type} [Field k] [NumberField k] [Field E] [CharZero E] [Algebra k E] [IsAlgClosure k E]

theorem exists_fixing_ramification_element (F : IntermediateField k E) [FiniteDimensional k F] (φ : E ≃ₐ[ℚ] rational_alg_closure)
    (eA : rational_alg_closure →+* PadicAlgCl p) :
    valuation_inertia_condition (extended_valuation_subring (eA.comp (φ : E →+* rational_alg_closure))) p
      {τ | τ ∈ F.fixingSubgroup ∧ ramification_condition (extended_valuation_subring (eA.comp (φ : E →+* rational_alg_closure))) 1 τ} := by
  set odd_box_size_mul_square := eA.comp (φ : E →+* rational_alg_closure)
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  let F' : padic_galois_group := (F.restrictScalars ℚ).map (φ : E →ₐ[ℚ] rational_alg_closure)
  have hF : FiniteDimensional ℚ F := Module.Finite.trans k F
  have : FiniteDimensional ℚ (F.restrictScalars ℚ) := hF
  have : FiniteDimensional ℚ F' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap (F.restrictScalars ℚ) (φ : E →ₐ[ℚ] rational_alg_closure)).toLinearEquiv
  have : NumberField F' := ⟨⟩
  have hmem : ∀ x ∈ F, φ x ∈ F' := fun x hx => ⟨x, hx, rfl⟩
  have step : ∀ a : E, (∀ τ ∈ {τ | τ ∈ F.fixingSubgroup ∧ ramification_condition (extended_valuation_subring odd_box_size_mul_square) 1 τ}, τ a = a) →
      ∃ w : F', ‖odd_box_size_mul_square a‖ = ‖eA w‖ := fun a ha => by
    refine Place_1.number_field_valuation_hypothesis_holds_1 F' p eA (φ a) fun g hg => ?_
    let τ : E ≃ₐ[k] E := AlgEquiv.ofRingEquiv (f := (φ.toRingEquiv.trans g.1).trans φ.symm.toRingEquiv)
      fun c => φ.injective (by
        change φ (φ.symm (g.1 (φ (algebraMap k E c)))) = φ (algebraMap k E c)
        rw [φ.apply_symm_apply]
        exact g.2 _ (hmem _ (F.algebraMap_mem c)))
    have hτ : ∀ x, φ (τ x) = g.1 (φ x) := fun x => φ.apply_symm_apply _
    have h_loc_13156 : τ ∈ {τ | τ ∈ F.fixingSubgroup ∧ ramification_condition (extended_valuation_subring odd_box_size_mul_square) 1 τ} := by
      refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => φ.injective (by
        rw [hτ]; exact g.2 _ (hmem x hx)), ramification_of_norm_congruence odd_box_size_mul_square τ 1 fun b hb => ?_⟩
      change ‖eA (φ (τ b - b ^ 1))‖ < 1
      rw [map_sub, hτ, map_pow]
      exact hg (φ b) hb
    rw [← hτ, ha τ h_loc_13156]
  obtain ⟨π, N, hN⟩ := exists_finite_uniformizer_power_range F' eA
  refine ((Set.finite_Iio N).image fun m => (extended_valuation_subring odd_box_size_mul_square).valuation (φ.symm (π ^ m))).subset ?_
  rintro γ ⟨hlo, hhi, a, ha, rfl⟩
  have hp : ‖odd_box_size_mul_square (p : E)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact ProjectiveCoordinateCover.norm_prime_padic_alg_closure
  rw [valuation_le_iff_div_mem, hp] at hlo
  rw [← map_one (extended_valuation_subring odd_box_size_mul_square).valuation, valuation_le_iff_div_mem, map_one, norm_one] at hhi
  obtain ⟨w, hw⟩ := step a ha
  obtain ⟨m, hm, hmw⟩ := hN w w.2 (hw ▸ hlo) (hw ▸ hhi)
  refine ⟨m, hm, ?_⟩
  rw [valuation_eq_iff_norm_eq]
  change ‖eA (φ (φ.symm (π ^ m)))‖ = ‖odd_box_size_mul_square a‖
  rw [φ.apply_symm_apply, map_pow, norm_pow, hw, hmw]

end Values

theorem ramification_subgroup_criterion : ramification_subgroup_condition := by
  intro k E _ _ _ _ _ T
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] rational_alg_closure := IsAlgClosure.equiv ℚ E rational_alg_closure
  have hd : ∀ t : E, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • t) := fun t =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic t)).exists_integral_multiple
  choose d has_matrix_derivative_at_ratio hdi using hd
  obtain ⟨p, h_monic_25, hp⟩ := Nat.exists_infinite_primes (T.sup fun t => (d t).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  let eA : rational_alg_closure →+* PadicAlgCl p := (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] PadicAlgCl p).toRingHom
  let odd_box_size_mul_square := eA.comp (φ : E →+* rational_alg_closure)
  refine ⟨p, extended_valuation_subring odd_box_size_mul_square, hp, ?_, fun t ht => ?_, fun F hF => ⟨?_, exists_fixing_ramification_element F φ eA⟩⟩
  · rw [valuation_subring_lt_one_iff, map_natCast]
    exact ProjectiveCoordinateCover.padic_norm_nat_cast_lt_one.2 dvd_rfl
  · have hlt : (d t).natAbs < p := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Finset.le_sup (f := fun t => (d t).natAbs + 1) ht).trans h_monic_25)
    have := norm_le_one_of_integral_2 ((hdi t).map odd_box_size_mul_square.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, padic_norm_int_eq_one_1 p (has_matrix_derivative_at_ratio t) hlt, one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hσ⟩ := exists_frobenius_lift F odd_box_size_mul_square
    exact ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ramification_of_norm_congruence odd_box_size_mul_square _ q hσ⟩

end ramification_subgroup_condition
end Corollaries_1.LogCotangent_1
