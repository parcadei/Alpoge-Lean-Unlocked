module
public import P.PolynomialCoordinateEndomorphism_M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 NumberField Polynomial

namespace NumberFieldPolynomial_7

theorem aeval_map_int {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]

theorem witt_int_cast_coeff_zero (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 = (n : PrimeLocalAnalysis.padic_matrix_set_transform p) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) n

theorem is_unit_int_cast_of_not_dvd (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [witt_int_cast_coeff_zero]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p n).1 h0)

theorem witt_vector_char_zero_2 (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (PrimeLocalAnalysis.padic_matrix_set_transform p)
    rw [h] at h1
    simp at h1
  have h_loc_24055 : IsUnit (m : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
    have := is_unit_int_cast_of_not_dvd p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [h_loc_24055.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1

end NumberFieldPolynomial_7

namespace NumberFieldPolynomial_7

theorem exists_injective_padic_coordinates {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : MonicFieldPresentation F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → PrimeLocalAnalysis.padic_matrix_set_transform p, Function.Injective a ∧
      ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have h_ne_zero_901 : (Δ : PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.exists_integer_of_power_basis_exists_root
  have has_deriv_at_radial_eval : ∀ a : PrimeLocalAnalysis.padic_matrix_set_transform p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : PrimeLocalAnalysis.padic_matrix_set_transform p) = 0 := by simpa [ha, hd] using h1.symm
    exact h_ne_zero_901 h2
  set fb := f.map (algebraMap ℤ (PrimeLocalAnalysis.padic_matrix_set_transform p)) with hfb
  have h_monic_17 : fb.Monic := hT.monic.map _
  have exists_weighted_homogeneous_monic_relation : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.nat_degree_eq_1
  have hcard : fb.roots.card = d := by
    rw [← exists_weighted_homogeneous_monic_relation]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (PrimeLocalAnalysis.padic_matrix_set_transform p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      ← hfb] at h1
    have hu : C (Δ : PrimeLocalAnalysis.padic_matrix_set_transform p)⁻¹ * C (algebraMap ℤ (PrimeLocalAnalysis.padic_matrix_set_transform p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ h_ne_zero_901, C_1]
    refine ⟨C (Δ : PrimeLocalAnalysis.padic_matrix_set_transform p)⁻¹ * A.map (algebraMap ℤ (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      C (Δ : PrimeLocalAnalysis.padic_matrix_set_transform p)⁻¹ * B.map (algebraMap ℤ (PrimeLocalAnalysis.padic_matrix_set_transform p)), ?_⟩
    linear_combination (C (Δ : PrimeLocalAnalysis.padic_matrix_set_transform p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots h_monic_17.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : PrimeLocalAnalysis.padic_matrix_set_transform p),
    fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, has_deriv_at_radial_eval _ hm⟩

theorem aeval_zero_of_generator_relation {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : MonicFieldPresentation F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.nat_degree_eq_1
    rw [h1, natDegree_one] at this
    omega
  have hlt : (h %ₘ f).natDegree < d := hT.nat_degree_eq_1 ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => (h %ₘ f).coeff i) hsum.symm
  have hr0 : h %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]

def one_or_variable_of_coordinate {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

theorem indexed_relation_polynomial_zero {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    one_or_variable_of_coordinate co 0 = 0 := by simp [one_or_variable_of_coordinate]

theorem indexed_relation_polynomial_add {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    one_or_variable_of_coordinate co (x + y) = one_or_variable_of_coordinate co x + one_or_variable_of_coordinate co y := by
  simp [one_or_variable_of_coordinate, Finset.sum_add_distrib, add_mul]

theorem eval_indexed_relation_polynomial {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (one_or_variable_of_coordinate co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [one_or_variable_of_coordinate]

theorem aeval_relation_polynomial_eq_mul {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : MonicFieldPresentation F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (one_or_variable_of_coordinate co x) = (Δ : 𝓞 F) * x := by
  rw [eval_indexed_relation_polynomial, hT.coord]
  simp [zsmul_eq_mul]

def scaled_multiplicativity {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (one_or_variable_of_coordinate co 1) = 1)
    (hm : ∀ x y, u * aeval β (one_or_variable_of_coordinate co (x * y)) = u * aeval β (one_or_variable_of_coordinate co x) * (u * aeval β (one_or_variable_of_coordinate co y))) :
    𝓞 F →+* W where
  toFun x := u * aeval β (one_or_variable_of_coordinate co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [indexed_relation_polynomial_zero]
  map_add' x y := by simp [indexed_relation_polynomial_add, mul_add]

theorem relation_eval_eq_mul_aeval {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : scaled_multiplicativity co u β h1 hm x = u * aeval β (one_or_variable_of_coordinate co x) := rfl

end NumberFieldPolynomial_7

namespace NumberFieldPolynomial_7

theorem alg_hom_ext_primitive_element {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : MonicFieldPresentation F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y

end NumberFieldPolynomial_7

open NumberFieldPolynomial_7 in
theorem number_field_polynomial_criterion_23 : witt_norm_factorization_of_polynomial_condition := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, h_arg_12119, ha⟩ := exists_injective_padic_coordinates hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have h_inj_176 : Function.Injective α := fun i j h => h_arg_12119 (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := is_unit_int_cast_of_not_dvd p Δ hΔ
  set u : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) := ↑hu.unit⁻¹
  have h_loc_23067 : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) * aeval (α i) (one_or_variable_of_coordinate co (x * y)) =
      aeval (α i) (one_or_variable_of_coordinate co x) * aeval (α i) (one_or_variable_of_coordinate co y) := by
    intro i x y
    have := aeval_zero_of_generator_relation hT (α i) (hα i).1 (C Δ * one_or_variable_of_coordinate co (x * y) - one_or_variable_of_coordinate co x * one_or_variable_of_coordinate co y) (by
      simp only [map_sub, map_mul, aeval_C, aeval_relation_polynomial_eq_mul hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have bounded_field_representation_one : ∀ i, aeval (α i) (one_or_variable_of_coordinate co 1) = (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
    intro i
    have := aeval_zero_of_generator_relation hT (α i) (hα i).1 (one_or_variable_of_coordinate co 1 - C Δ) (by
      simp only [map_sub, aeval_C, aeval_relation_polynomial_eq_mul hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := fun i =>
    scaled_multiplicativity co u (α i) (by rw [bounded_field_representation_one]; exact h_loc_23067) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (one_or_variable_of_coordinate co (x * y))) * h_loc_23067)
  refine ⟨σ, fun x => ?_⟩
  haveI := witt_vector_char_zero_2 p
  let ι : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) →+*
      AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) :=
    (algebraMap (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
      (AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))))).comp
      (algebraMap (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
      (AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))) :=
    charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have h_loc_17728 : (Δ : AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
      ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))))
      with h_le_4646
    have h_ne_zero_823 : fL ≠ 0 := (hT.monic.map _).ne_zero
    have scaled_root_bound : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots h_ne_zero_823, IsRoot, h_le_4646, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := aeval_map_int (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [aeval_map_int, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact scaled_root_bound _ hτ
      · exact scaled_root_bound _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i => ι (α i)) from hι.comp h_inj_176),
      Finset.card_univ, Fintype.card_fin, h_le_4646, hT.monic.natDegree_map, hT.nat_degree_eq_1] at hc
    omega
  choose Φ hΦ using hex
  have h_inj_125 : Function.Injective Φ := fun τ τ' h =>
    alg_hom_ext_primitive_element hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨h_inj_125, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
      τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := aeval_map_int (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (one_or_variable_of_coordinate co x)
    have e2 := aeval_map_int ι (α (Φ τ)) (one_or_variable_of_coordinate co x)
    have spe_100 : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [spe_100, e2, aeval_relation_polynomial_eq_mul hT] at e1
    have finite_prime_condition_of_max_valuation_diff : aeval (α (Φ τ)) (one_or_variable_of_coordinate co x) = (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) * σ (Φ τ) x := by
      simp only [σ, relation_eval_eq_mul_aeval]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) u, h_loc_23067, one_mul]
    rw [finite_prime_condition_of_max_valuation_diff, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ h_loc_17728 e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
        τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) exists_ad_nilpotent_eigenvector_of_row_pairings).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
        rw [map_intCast, map_intCast]

end w_arith
