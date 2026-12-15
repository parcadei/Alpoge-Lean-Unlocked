import P.ExistsUniformModelThreshold_M90124

open MvPolynomial
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

abbrev relative_polynomial (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

def cyclotomic_eval_hom : MvPolynomial σ K →ₐ[K] MvPolynomial φ (relative_polynomial f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

theorem cyclotomic_eval_range (v : φ) : cyclotomic_eval_hom f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [cyclotomic_eval_hom, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

private theorem cyclotomic_eval_complement {s : σ} (h : s ∉ Set.range f) :
    cyclotomic_eval_hom f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [cyclotomic_eval_hom, aeval_X, dite_eq_right h]

private theorem relative_map_constant (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (relative_polynomial f K) (C r) =
      algebraMap K (relative_polynomial f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (relative_polynomial f K),
    MvPolynomial.algebraMap_eq]

private def split_variables_hom :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

private def merge_polynomial_variables :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

private theorem relative_transform_left_inverse (p : MvPolynomial σ K) : merge_polynomial_variables f (split_variables_hom f p) = p := by
  have key : (merge_polynomial_variables f).comp (split_variables_hom f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [split_variables_hom, merge_polynomial_variables, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          split_variables_hom, aeval_X, dite_eq_left h, merge_polynomial_variables, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [split_variables_hom, aeval_X, dite_eq_right h, merge_polynomial_variables]
  exact DFunLike.congr_fun key p

private theorem cyclotomic_eval_eq_map (p : MvPolynomial σ K) :
    cyclotomic_eval_hom f p = MvPolynomial.map (algebraMap _ (relative_polynomial f K)) (split_variables_hom f p) := by
  have key : (cyclotomic_eval_hom f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (relative_polynomial f K))).comp (split_variables_hom f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, relative_map_constant]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [cyclotomic_eval_hom, split_variables_hom, aeval_X, dite_eq_left h]
      · simp [cyclotomic_eval_hom, split_variables_hom, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

theorem cyclotomic_eval_injective : Function.Injective (cyclotomic_eval_hom f (K := K)) := by
  intro p q h
  rw [cyclotomic_eval_eq_map, cyclotomic_eval_eq_map] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (relative_polynomial f K)) h
  rw [← relative_transform_left_inverse f p, ← relative_transform_left_inverse f q, h']

private theorem cyclotomic_eval_rename (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    cyclotomic_eval_hom f (rename Subtype.val q) = C (algebraMap _ (relative_polynomial f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [cyclotomic_eval_hom, MvPolynomial.algebraMap_eq, relative_map_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, cyclotomic_eval_complement f s.2]

theorem is_unit_eval_of_supported_compl {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (cyclotomic_eval_hom f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (relative_polynomial f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (relative_polynomial f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [cyclotomic_eval_rename f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

def lift_relative_polynomial_hom (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (relative_polynomial f K) →ₐ[relative_polynomial f K] MvPolynomial φ (MvPolynomial φ (relative_polynomial f K)) :=
  aeval fun v => MvPolynomial.map (cyclotomic_eval_hom f (K := K)).toRingHom (τ (X (f v)))

theorem lift_relative_polynomial_apply (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    lift_relative_polynomial_hom f τ (cyclotomic_eval_hom f Q) = MvPolynomial.map (cyclotomic_eval_hom f (K := K)).toRingHom (τ Q) := by
  have key : (lift_relative_polynomial_hom f τ).toRingHom.comp (cyclotomic_eval_hom f (K := K)).toRingHom =
      (MvPolynomial.map (cyclotomic_eval_hom f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, lift_relative_polynomial_hom, cyclotomic_eval_hom]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [cyclotomic_eval_range, lift_relative_polynomial_hom]
      · simp [cyclotomic_eval_complement f h, lift_relative_polynomial_hom, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

def relative_coefficient_hom : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (relative_polynomial f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (cyclotomic_eval_hom f (K := K)).toRingHom)

private theorem exists_constant_denominator_for_polynomial {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

private theorem exists_mv_polynomial_denominator {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

private theorem exists_denominator_of_mem_span {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

private abbrev relative_denominators (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

private theorem exists_relative_polynomial_denominator (y : MvPolynomial φ (relative_polynomial f K)) :
    ∃ d ∈ relative_denominators f K, ∃ x, (cyclotomic_eval_hom f (K := K)).toRingHom x = (cyclotomic_eval_hom f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [cyclotomic_eval_rename, cyclotomic_eval_rename, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, cyclotomic_eval_range, mul_assoc]⟩

theorem monic_relation_descent (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (relative_polynomial f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (relative_polynomial f K)))) ∈ Ideal.span (relative_coefficient_hom f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := exists_denominator_of_mem_span (relative_coefficient_hom f) _
    (exists_mv_polynomial_denominator _ _ (exists_constant_denominator_for_polynomial _ _ (exists_relative_polynomial_denominator f))) G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := cyclotomic_eval_hom f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      relative_coefficient_hom f (C M) = C (M.map (cyclotomic_eval_hom f (K := K)).toRingHom) := by
    intro M
    simp [relative_coefficient_hom]
  have hd : relative_coefficient_hom f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have h_loc_19113 : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (cyclotomic_eval_hom f (K := K)).toRingHom)
      (Polynomial.map_injective _ (cyclotomic_eval_injective f))
    change relative_coefficient_hom f x = relative_coefficient_hom f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [relative_coefficient_hom, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have h_loc_6033 : M.map (cyclotomic_eval_hom f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [h_loc_19113, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply cyclotomic_eval_injective f
    have h1 := Polynomial.leadingCoeff_map_of_injective (cyclotomic_eval_injective f (K := K)) M
    rw [h_loc_6033, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, h_loc_19113 ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end w_arith.MultivariatePolynomialCoefficients
