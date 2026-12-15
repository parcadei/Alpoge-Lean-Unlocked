module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exists_embedding_extension {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with h_loc_20177
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with h_arg_1052
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have eva_108 : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot eva_108 (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, h_loc_20177, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma parameter_is_algebraic (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (prime_complex_parameter p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma valuation_le_one_on_cyclotomic_ring (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ prime_complex_subring p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := parameter_is_algebraic p
  have hle : prime_complex_subring p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [prime_complex_subring, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma mul_vec_comp_eq_product {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma mul_vec_inverse_mod_prime {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [mul_vec_comp_eq_product]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma inverse_mul_vec_cancel {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [mul_vec_comp_eq_product]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma algebraic_scaled_torsion_coordinate (hT : KroneckerReductionHypotheses) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (modular_discriminant τ)) :
    IsAlgebraic ℚ ((valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p i.1 σ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := fun i : ι' => hT.prime_residue_condition_75 k p i.1 i.2
  choose β h_mem_1065 h_arg_13107 using parabolic_lie_automorphism_exp_of_nilpotent_ad
  let c : ι' → ℕ → E := fun i n => ⟨β i n, valuation_le_one_on_cyclotomic_ring p _ (h_mem_1065 i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← inverse_mul_vec_cancel g w, h0, Matrix.mulVec_zero]
  have h_le_562 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact mul_vec_inverse_mod_prime γ i.1
    · ext1
      exact inverse_mul_vec_cancel γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.prime_residue_condition_116 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        mul_vec_inverse_mod_prime]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (h_arg_13107 i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.finite_ideal_condition_4 E ⊤ ι' F p p c (Fact.out : p.Prime).pos h_le_562
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have h_le_5530 : modular_discriminant τ = algebraMap E ℂ ⟨modular_discriminant τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [h_le_5530, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have h_mem_1286 : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 h_mem_1286
  have hy : F ⟨v, wed_100⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨h_ne_zero_368, scaled_root_bound⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, wed_100⟩ τ) := by
    refine ⟨Q', fun h => h_ne_zero_368 ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact scaled_root_bound
  exact halg.restrictScalars ℚ

private lemma exists_modular_hecke_representative {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (dif_105 : A.det = l) (hA : PrescribedLocalFactors A τ₀ τ₀) :
    ∃ x ∈ triple_indices l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← dif_105, Matrix.det_fin_two]
  set symmetric_shear_conjugation : ℤ := (Int.gcd a c : ℤ) with hg0
  have h_ne_zero_540 : symmetric_shear_conjugation ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have h_lt_1154 : 0 < symmetric_shear_conjugation := lt_of_le_of_ne (by positivity) (Ne.symm h_ne_zero_540)
  obtain ⟨α, hα⟩ : symmetric_shear_conjugation ∣ a := Int.gcd_dvd_left ..
  obtain ⟨h_arg_6354, hγ⟩ : symmetric_shear_conjugation ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have h_loc_9115 : symmetric_shear_conjugation = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + h_arg_6354 * t' = 1 := by
    apply mul_left_cancel₀ h_ne_zero_540
    linear_combination -h_loc_9115 - s * hα - t' * hγ
  set e := α * d - b * h_arg_6354
  have hle : (l : ℤ) = symmetric_shear_conjugation * e := by rw [← hdet', hα, hγ]; ring
  have h_lt_18 : 0 < e := by
    have : (0 : ℤ) < symmetric_shear_conjugation * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this h_lt_1154.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h_lt_18.ne'
  have twisted_real_part_cosine_bound : r < e := Int.emod_lt_of_pos _ h_lt_18
  let g : SL(2, ℤ) := ⟨!![s - t * h_arg_6354, t' + t * α; -h_arg_6354, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg h_lt_18.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [triple_indices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have h_loc_13040 : (a : ℂ) = symmetric_shear_conjugation * α := by exact_mod_cast hα
    have h_loc_2419 : (c : ℂ) = symmetric_shear_conjugation * h_arg_6354 := by exact_mod_cast hγ
    have h_loc_15514 : (symmetric_shear_conjugation : ℂ) = a * s + c * t' := by exact_mod_cast h_loc_9115
    have h_loc_1135 : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * h_arg_6354 : ℤ) := by exact_mod_cast hr
    have h_loc_10855 : (α : ℂ) * s + h_arg_6354 * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * h_arg_6354 : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have h_loc_2820 : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have h_loc_20745 : ((Int.gcd a c : ℕ) : ℂ) = (symmetric_shear_conjugation : ℂ) := by rw [hg0, Int.cast_natCast]
    have h_loc_1818 : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, h_loc_2820, h_loc_20745, h_loc_1135]
    push_cast
    have h_loc_12050 : ((α : ℂ) * d - b * h_arg_6354) = (c * τ₀ + d) * (-h_arg_6354 * τ₀ + α) := by
      linear_combination (-(h_arg_6354 : ℂ)) * h_loc_1818 + (τ₀ : ℂ) * h_arg_6354 * h_loc_13040 - (τ₀ : ℂ) * α * h_loc_2419
    have h_loc_12509 : (e : ℂ) = α * d - b * h_arg_6354 := by simp only [e]; push_cast; ring
    have lie_bracket_eq_zero_of_ne : (e : ℂ) ≠ 0 := by exact_mod_cast h_lt_18.ne'
    have hden : (-(h_arg_6354 : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply lie_bracket_eq_zero_of_ne
      rw [h_loc_12509, h_loc_12050, h0, mul_zero]
    have h_loc_7215 : ((α : ℂ) * d - b * h_arg_6354) ≠ 0 := by rw [← h_loc_12509]; exact lie_bracket_eq_zero_of_ne
    rw [div_eq_div_iff hden h_loc_7215]
    have h_loc_10755 : (symmetric_shear_conjugation : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * h_arg_6354)) =
        (c * τ₀ + d) * ((s - t * h_arg_6354) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (h_arg_6354 : ℂ)) * h_loc_1818 + (τ₀ : ℂ) * h_loc_15514 + t * τ₀ * h_arg_6354 * h_loc_13040
        - t * τ₀ * α * h_loc_2419
    linear_combination ((s - t * (h_arg_6354 : ℂ)) * τ₀ + (t' + t * α)) * h_loc_12050 - (-(h_arg_6354 : ℂ) * τ₀ + α) * h_loc_10755

theorem exists_extension_of_complex_embedding (hT : KroneckerReductionHypotheses) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = prime_complex_parameter p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        PrescribedLocalFactors A τ₀ τ₀ → (∃ x : M, ιM x = modular_discriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀ := by
  classical
  obtain ⟨F, -, h_arg_11775, -, h_arg_10934⟩ := hT.prime_polynomial_condition_31 l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at h_arg_11775
    exact absurd h_arg_11775 (by norm_num)
  set DifferentialGeneratingSystem := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have h_loc_10911 : ∀ z ∈ DifferentialGeneratingSystem, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have int_109 : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact int_109.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → PrescribedLocalFactors A τ₀ τ₀ →
      modular_discriminant τ₀ ∈ DifferentialGeneratingSystem := by
    intro τ₀ A dif_105 hA
    obtain ⟨x₀, hx₀, g, hg⟩ := exists_modular_hecke_representative hl.pos dif_105 hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ triple_indices l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [triple_indices, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have has_fderiv_at_im_of_has_deriv_at : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, h_arg_10934 τ₀ pt exists_ad_nilpotent_eigenvector_of_row_pairings]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [exists_ad_nilpotent_eigenvector_of_row_pairings x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.fiber_card_prod_le_card_fin.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr h_loc_17938 using hT.fiber_card_prod_le_card_fin.1
  set W : Finset ℂ := ((DifferentialGeneratingSystem ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (valuation_exponent_1 t.2.1 p : ℂ) * modular_torsion_coordinate t.2.1 p t.2.2 (τr t.1))
  have h_loc_13403 : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩ := Finset.mem_filter.1 ht
    refine algebraic_scaled_torsion_coordinate hT p t.2.1 t.2.2 height_pair_one _ ?_
    rw [h_loc_17938]
    exact h_loc_10911 _ (Finset.mem_product.1 mem_base_of_mem_dvr_localizations).1
  obtain ⟨M, hM, h_loc_12930, h_loc_23854, ιM, h_loc_24636, hS⟩ := exists_embedding_extension ι
    (insert (prime_complex_parameter p) (DifferentialGeneratingSystem ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact parameter_is_algebraic p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact h_loc_10911 z hz
    · exact h_loc_13403 z hz)
  refine ⟨M, hM, h_loc_12930, h_loc_23854, ιM, h_loc_24636, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A dif_105 hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A dif_105 hA))), fun k v wed_100 => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.fiber_card_prod_le_card_fin.2 (τr (modular_discriminant τ₀)) τ₀).1 (h_loc_17938 _)
  have eva_108 : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply wed_100
    rw [← mul_vec_inverse_mod_prime g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(modular_discriminant τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A dif_105 hA, Finset.mem_univ _⟩, eva_108⟩, ?_⟩
  simp only
  rw [← hT.prime_residue_condition_116 k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (modular_discriminant τ₀)),
    mul_vec_inverse_mod_prime, hg]

end Corollaries_1
