module
public import P.TorsionEmbeddingProperty_M76378
public import P.ModularDiscriminantEqJInv_M29589

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def permutation_orbit_polynomial_1 {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem map_orbit_polynomial {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (permutation_orbit_polynomial_1 E z) = permutation_orbit_polynomial_1 E (fun a => f (z a)) := by
  simp [permutation_orbit_polynomial_1, map_prod, map_sub, map_sum, map_mul]

private theorem valuation_le_one_of_orbit_coeffs {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((permutation_orbit_polynomial_1 E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (permutation_orbit_polynomial_1 E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, permutation_orbit_polynomial_1, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (permutation_orbit_polynomial_1 E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(permutation_orbit_polynomial_1 E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have h_monic_17 : (MvPolynomial.aeval s (permutation_orbit_polynomial_1 E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_monic_17
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem valuation_orbit_congruence {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((permutation_orbit_polynomial_1 E x).coeff m - (permutation_orbit_polynomial_1 E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (permutation_orbit_polynomial_1 E x') = MvPolynomial.map r (permutation_orbit_polynomial_1 E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (map_orbit_polynomial O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (map_orbit_polynomial O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (permutation_orbit_polynomial_1 E x')) = 0 := by
    rw [map_orbit_polynomial, permutation_orbit_polynomial_1, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, map_orbit_polynomial, permutation_orbit_polynomial_1, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def torsion_index_action (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem reduced_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def torsion_modular_value (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else valuation_exponent_1 b.1 p * modular_torsion_coordinate b.1 p b.2 τ

private theorem exists_torsion_fourier_expansion (hE : torsion_coordinate_fourier_expansion) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧ fourier_expansion_condition p p (torsion_modular_value p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : torsion_modular_value p b = fun _ => 0 := funext fun τ => by simp [torsion_modular_value, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : torsion_modular_value p b = fun τ => (valuation_exponent_1 b.1 p : ℂ) * modular_torsion_coordinate b.1 p b.2 τ :=
      funext fun τ => by simp [torsion_modular_value, h]
    rwa [hf']

private theorem torsion_value_smul (hL : modular_torsion_coordinate_invariance) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    torsion_modular_value p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = torsion_modular_value p b τ := by
  by_cases h : b.2 = 0
  · simp [torsion_modular_value, h]
  · simp only [torsion_modular_value, h, reduced_mul_vec_ne_zero g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem mem_support_of_local_restriction {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    {c : ℂ} (hc : c ∈ prime_complex_subring p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have scaled_root_bound : prime_complex_parameter p ^ p = 1 := by
    rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_lt_49 : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, scaled_root_bound, map_one])
  have bounded_specialize_integer_variables : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, h_lt_49, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, bounded_specialize_integer_variables, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem exists_integral_eval_coeffs {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    (c : Polynomial (prime_complex_subring p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (prime_complex_subring p).subtype (ιM t) c := by
  choose d exists_normalized_moment_derivative has_deriv_at_linear_mul_difference using fun i => mem_support_of_local_restriction v ιM p hζ (c.coeff i).2
  refine ⟨d, exists_normalized_moment_derivative, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, has_deriv_at_linear_mul_difference]
  rfl

private theorem valuation_sum_mul_pow_le_one {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem valuation_sum_pow_congr {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem torsion_reduction_of_kronecker (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_loc_24636 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    (commute_adjoin_of_commute_pow : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → PrescribedLocalFactors A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (h_mem_1544 : q.valuation K (jInv_1 W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀) (j₀ : M) (degree_budget : ιM j₀ = modular_discriminant τ₀)
    (h_loc_8553 : w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (weierstrass_point_coordinate k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, h_arg_6782, -⟩ := id hτ
  set V := w'.valuation M
  set matrix_difference_condition := algebraMap L M (algebraMap K L (jInv_1 W)) with h_arg_8927
  have h_ne_zero_526 : ιM matrix_difference_condition = modular_discriminant τ := by
    have h1 : ιM matrix_difference_condition = ι (algebraMap K L (jInv_1 W)) := RingHom.congr_fun h_loc_24636 _
    have h_loc_21985 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, modular_discriminant_eq_j_inv hT.modular_value_1 _ h_loc_21985 Λ hΛ τ h_arg_6782]
    simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_loc_1105 : V matrix_difference_condition ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [h_arg_8927, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' h_mem_1544 _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = matrix_difference_condition - (matrix_difference_condition - j₀) by ring]
    exact V.map_sub_le h_loc_1105 h_loc_8553.le
  let _ := torsion_index_action p
  obtain ⟨H, hH⟩ := hT.symmetric (prime_complex_subring p) (Fin 3 × (Fin 2 → ZMod p)) p p (torsion_modular_value p)
    (Fact.out : p.Prime).pos (exists_torsion_fourier_expansion hT.prime_residue_condition_75 p)
    (fun g b τ => torsion_value_smul hT.prime_residue_condition_116 p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with h_loc_18443
  have h_loc_1896 : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let definable_exists_coordinates : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (weierstrass_point_coordinate b.1 p W (e b.2))
  have hxv : ∀ b, ιM (definable_exists_coordinates b) = torsion_modular_value p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [definable_exists_coordinates, torsion_modular_value, h]
    · simp only [definable_exists_coordinates, torsion_modular_value, h, ite_false]
      rw [← torsion_embedding_property ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun h_loc_24636 _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = torsion_modular_value p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [torsion_modular_value, h]⟩
    · obtain ⟨y, hy⟩ := commute_adjoin_of_commute_pow τ₀ A hA h_loc_20386 b.1 b.2 h
      exact ⟨y, by simp [torsion_modular_value, h, hy]⟩
  choose integer_constraint_entry hyv using hy
  have h_loc_12602 : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = torsion_modular_value p b t) →
      MvPolynomial.map ιM (permutation_orbit_polynomial_1 E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (prime_complex_subring p).subtype (modular_discriminant t)) H := by
    intro z t hz
    rw [map_orbit_polynomial]
    simp only [hz, permutation_orbit_polynomial_1]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (permutation_orbit_polynomial_1 E definable_exists_coordinates).coeff m = ∑ i ∈ (H.coeff m).support, d i * matrix_difference_condition ^ i ∧
      (permutation_orbit_polynomial_1 E integer_constraint_entry).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := exists_integral_eval_coeffs V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, h_ne_zero_526, ← MvPolynomial.coeff_map, h_loc_12602 definable_exists_coordinates τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, degree_budget, ← MvPolynomial.coeff_map, h_loc_12602 integer_constraint_entry τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have h_loc_7920 := valuation_le_one_of_orbit_coeffs V E h_loc_1896 definable_exists_coordinates fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact valuation_sum_mul_pow_le_one V _ d hd h_loc_1105
  have h_loc_2761 := valuation_le_one_of_orbit_coeffs V E h_loc_1896 integer_constraint_entry fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact valuation_sum_mul_pow_le_one V _ d hd hj0
  obtain ⟨σ, hσ, h_arg_2849⟩ := valuation_orbit_congruence V E h_loc_1896 definable_exists_coordinates integer_constraint_entry h_loc_7920 h_loc_2761 fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact valuation_sum_pow_congr V _ d hd h_loc_1105 hj0 h_loc_8553
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v wed_100 => ⟨integer_constraint_entry (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← torsion_value_smul hT.prime_residue_condition_116 p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [torsion_modular_value, wed_100]
  · simpa [definable_exists_coordinates, wed_100] using h_arg_2849 (k, v)

end Corollaries_1
