module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
import P.DedekindFieldConditionHolds_M22354
import all P.HasSumBivariateProduct_M46442

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open UpperHalfPlane Polynomial
open scoped MatrixGroups NNReal

private lemma primitive_root_of_standard_character (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have ten_101 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma exists_cyclotomic_embedding_into_subfield {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K) :
    ∃ ι : CyclotomicField p ℚ →+* ℂ, ∀ x, ι x ∈ K := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  set ζ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  set ι : CyclotomicField p ℚ →+* ℂ := (IsAlgClosed.lift : CyclotomicField p ℚ →ₐ[ℚ] ℂ).toRingHom
    with hι
  have h_mem_1909 : ι ζ ∈ K := by
    obtain ⟨i, -, hi⟩ := (primitive_root_of_standard_character p).eq_pow_of_pow_eq_one
      (hζ.map_of_injective ι.injective).pow_eq_one
    rw [← hi]
    exact pow_mem (hcyc _ (Subring.subset_closure rfl)) i
  refine ⟨ι, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField p ℚ)) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact h_mem_1909
  | algebraMap q =>
    have hq : ι (algebraMap ℚ (CyclotomicField p ℚ) q) = (q : ℂ) := by
      rw [hι, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, eq_ratCast]
    rw [hq]
    exact SubfieldClass.ratCast_mem K q
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

theorem modular_matrix_expansion {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (K : Subfield ℂ)
    (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K) (v' : Valuation K ℝ≥0) {τ₁ τ₂ : ℍ}
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)) (hs : ∀ X ∈ s, is_matrix_lift ψ X ∧ PrescribedLocalFactors X τ₁ τ₂ ∧ -X ∉ s)
    {T₁ T₂ : ℍ → ℂ}
    (hl₁ : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₁ (γ • z) = T₁ z)
    (hl₂ : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (γ • z) = T₂ z)
    (he₁ : ∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₁ (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1)
    (he₂ : ∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₂ (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1)
    (hv₁ : ∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₁ ≠ γ • τ₁) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₁) ≤ ε →
        ‖T₁ z‖ ≤ C * ε ^ (N * s.card))
    (hv₂ : ∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₂ ≠ γ • τ₂) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₂) ≤ ε →
        ‖T₂ z‖ ≤ C * ε ^ (N * s.card)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) K)) (ιF : Type) (_ : Fintype ιF)
      (F : ιF → ℍ → ℍ → ℂ), Q.Monic ∧
      (∀ i (e : Fin 2 →₀ ℕ), v' ((Q.coeff i).coeff e) ≤ 1) ∧
      (∀ i, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
        ‖MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] (MvPolynomial.map K.subtype (Q.coeff i))‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * s.card))) ∧
      (∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂]).comp
        (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂))) ∧
      (∃ k, ∀ z₁ z₂, F k z₁ z₂ = R ψ z₁ z₂ * T₁ z₁ * T₂ z₂) ∧
      ∀ k, ∃ g h : SL(2, ℤ), ∀ z₁ z₂,
        F k z₁ z₂ = R ψ (g • z₁) (h • z₂) * T₁ (g • z₁) * T₂ (h • z₂) := by
  classical
  obtain ⟨ι, hK⟩ := exists_cyclotomic_embedding_into_subfield K hcyc
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨d, F, P, h_loc_12157, h_loc_20946, ⟨i₀, hi₀⟩, hFg⟩ :=
    integral_matrix_expansion_bound dedekind_field_condition_holds_13
      (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) hR ψ hψ K hK v' hl₁ hl₂ he₁ he₂
  have hc₁ : Continuous T₁ := by
    obtain ⟨B, φ, hφ, -⟩ := he₁ 1
    simpa using hφ.1.continuous
  have hc₂ : Continuous T₂ := by
    obtain ⟨B, φ, hφ, -⟩ := he₂ 1
    simpa using hφ.1.continuous
  set μ := N * s.card with hμ
  have hmem : ∀ i, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε →
      dist z₂ τ₂ ≤ ε → ‖F i z₁ z₂‖ ≤ C * ε ^ μ := by
    intro i
    obtain ⟨g, h, hgh⟩ := hFg i
    obtain ⟨C, r₀, hr₀, hC⟩ :=
      modular_matrix_family_relation hR ψ hψ s hs hc₁ hc₂ hv₁ hv₂ g h
    exact ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => (hgh z₁ z₂).symm ▸ hC z₁ z₂ ε hε h₁ h₂⟩
  choose ChainMatrixConditions cusp_norm_bounds hrf hCf using hmem
  have eva_108 : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  set r₁ := Finset.univ.inf' eva_108 cusp_norm_bounds with hr₁
  have h_lt_997 : 0 < r₁ := (Finset.lt_inf'_iff eva_108).2 fun i _ => hrf i
  set FilteredCoefficientConditions := ∑ i, |ChainMatrixConditions i| with mem_of_coeff_mem
  have h_le_3971 : ∀ i (z₁ z₂ : ℍ) (ε : ℝ), ε < r₁ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖F i z₁ z₂‖ ≤ FilteredCoefficientConditions * ε ^ μ := by
    intro i z₁ z₂ ε hε h₁ h₂
    have hε0 : 0 ≤ ε := dist_nonneg.trans h₁
    refine (hCf i z₁ z₂ ε (hε.trans_le (Finset.inf'_le _ (Finset.mem_univ i))) h₁ h₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 _)
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |ChainMatrixConditions i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  set E : ℕ → ℍ → ℍ → ℂ := fun k z₁ z₂ => (Finset.univ.val.map fun i => F i z₁ z₂).esymm k with hE
  have h_le_4664 : ∀ k (z₁ z₂ : ℍ) (ε : ℝ), ε < r₁ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖E k z₁ z₂‖ ≤ ((Finset.univ : Finset (Fin d)).powersetCard k).card * FilteredCoefficientConditions ^ k * ε ^ (k * μ) := by
    intro k z₁ z₂ ε hε h₁ h₂
    simp only [hE]
    rw [Finset.esymm_map_val]
    refine (norm_sum_le _ _).trans ?_
    have h_loc_5629 : ∀ u ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ‖∏ i ∈ u, F i z₁ z₂‖ ≤ FilteredCoefficientConditions ^ k * ε ^ (k * μ) := by
      intro u hu
      rw [Finset.mem_powersetCard] at hu
      rw [norm_prod]
      calc ∏ i ∈ u, ‖F i z₁ z₂‖ ≤ ∏ _i ∈ u, FilteredCoefficientConditions * ε ^ μ :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h_le_3971 i z₁ z₂ ε hε h₁ h₂
        _ = FilteredCoefficientConditions ^ k * ε ^ (k * μ) := by
          rw [Finset.prod_const, hu.2, mul_pow, ← pow_mul, mul_comm μ k]
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  set c : Fin d → MvPolynomial (Fin 2) K :=
    fun i => MvPolynomial.C ((-1) ^ (d - (i : ℕ))) * P (d - (i : ℕ)) with hc
  set Q : Polynomial (MvPolynomial (Fin 2) K) :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hQ
  have exists_weighted_homogeneous_monic_relation : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (d : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt c
  have h_monic_31 : Q.Monic := Polynomial.monic_X_pow_add exists_weighted_homogeneous_monic_relation
  have h_loc_7783 : Q.natDegree = d := by
    rw [hQ, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  have hcoeff : ∀ k, Q.coeff k = if k = d then 1 else if hk : k < d then c ⟨k, hk⟩ else 0 := by
    intro k
    rw [hQ, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_right hk.ne, ite_eq_right hk.ne,
        dite_eq_left hk, ite_eq_left rfl, zero_add]
    · rw [Finset.sum_eq_zero fun (i : Fin d) _ => ite_eq_right fun (h : k = (i : ℕ)) => hk (h ▸ i.2),
        dite_eq_right hk, add_zero]
  have hv1 : ∀ k : ℕ, v' ((-1 : K) ^ k) = 1 := fun k => by
    rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have h_loc_21616 : ∀ (k : ℕ) (hk : k < d) (z₁ z₂ : ℍ),
      MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] (MvPolynomial.map K.subtype (c ⟨k, hk⟩)) =
        (-1) ^ (d - k) * E (d - k) z₁ z₂ := by
    intro k hk z₁ z₂
    simp only [hc, hE, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, ← h_loc_20946]
    simp
  have height_bound_prod : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (Polynomial.X - Polynomial.C (F k z₁ z₂)) := by
    intro z₁ z₂
    set S : Multiset ℂ := Finset.univ.val.map fun i => F i z₁ z₂ with hS
    have h_le_2444 : Multiset.card S = d := by simp [hS]
    rw [show ∏ k, (Polynomial.X - Polynomial.C (F k z₁ z₂)) =
        (S.map fun u => Polynomial.X - Polynomial.C u).prod by rw [hS, Multiset.map_map]; rfl]
    ext k
    rw [Polynomial.coeff_map, hcoeff]
    by_cases hk : k ≤ d
    · rw [Multiset.prod_X_sub_C_coeff S (h_le_2444 ▸ hk), h_le_2444]
      rcases hk.lt_or_eq with hk | rfl
      · rw [ite_eq_right hk.ne, dite_eq_left hk, RingHom.comp_apply, h_loc_21616]
      · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [ite_eq_right (by omega), dite_eq_right (by omega), map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt]
      rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, h_le_2444]
      omega
  refine ⟨Q, Fin d, inferInstance, F, h_monic_31, fun i e => ?_, fun i => ?_, height_bound_prod, ⟨i₀, hi₀⟩, hFg⟩
  · rw [hcoeff]
    split_ifs with h1 h2
    · rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · rw [hc, MvPolynomial.coeff_C_mul, map_mul, hv1, one_mul]
      exact h_loc_12157 _ e
    · simp
  · rw [h_loc_7783]
    by_cases hi : i < d
    · refine ⟨((Finset.univ : Finset (Fin d)).powersetCard (d - i)).card * FilteredCoefficientConditions ^ (d - i), r₁, h_lt_997,
        fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
      rw [hcoeff, ite_eq_right hi.ne, dite_eq_left hi, h_loc_21616, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      exact h_le_4664 _ z₁ z₂ ε hε h₁ h₂
    · refine ⟨1, 1, one_pos, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
      rw [Nat.sub_eq_zero_of_le (not_lt.1 hi), zero_mul, pow_zero, hcoeff]
      split_ifs <;> simp

end Corollaries_1.SubspaceDegree
