module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365
public import P.UpperHalfPlanePoint_M88599
public import P.FinitePlaceOrderMap_M61091
public import P.ModularDiscriminantRhoEqZero_M94054
public import P.ModularDiscriminantSmul_M92674

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma reduced_matrix_inverse_identities (p : ℕ) (γ : SL(2, ℤ)) :
    γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 ∧
      (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 →
      A.map ((↑) : ℤ → ZMod p) * B.map ((↑) : ℤ → ZMod p) = 1 := by
    intro A B h
    have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma modular_torsion_coordinate_smul (h_mem_374 : modular_torsion_coordinate_invariance) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    modular_torsion_coordinate k p a (γ • τ) = modular_torsion_coordinate k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := h_mem_374 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (reduced_matrix_inverse_identities p γ).1, Matrix.one_mulVec] at h

private def nonzero_vector_perm {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
    (h₂ : M * M' = 1) : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0} where
  toFun i := ⟨M *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₁, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  invFun i := ⟨M' *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₂, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  left_inv i := Subtype.ext (by
    change M' *ᵥ (M *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])
  right_inv i := Subtype.ext (by
    change M *ᵥ (M' *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec])

private lemma special_j_value {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_discriminant (upper_half_plane_point c) = c := by
  rcases hc with rfl | rfl
  · have h : upper_half_plane_point 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [upper_half_plane_point, UpperHalfPlane.ρ]
    rw [h, modular_discriminant_rho_eq_zero]
    simp
  · have h : upper_half_plane_point 1728 = UpperHalfPlane.I := by simp [upper_half_plane_point]
    rw [h, modular_discriminant_at_i]
    norm_num

private lemma modular_torsion_value_zero (p : ℕ) (τ : ℍ) : modular_torsion_value p 0 τ = 0 := by
  simp [modular_torsion_value, scaled_period_vector, PeriodPair.weierstrassP_zero]

private lemma integral_of_prime_subring (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ prime_complex_subring p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : prime_complex_subring p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma integral_of_monic_eval_zero {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma is_integral_modular_torsion_coordinate (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_lt_508 : number_field_condition)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (modular_discriminant τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (modular_torsion_coordinate k p v τ₀) := by
  by_cases wed_100 : v = 0
  · subst wed_100
    have h : modular_torsion_coordinate k p 0 τ₀ = 0 := by fin_cases k <;> simp [modular_torsion_coordinate, modular_torsion_value_zero]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    valuation_exponent_1 k p * modular_torsion_coordinate k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ prime_complex_subring p) ∧ fourier_expansion_condition p p (F i) β := fun i => h_le_3977 k p i.1 i.2
  choose β h_le_3501 h_loc_3863 using hβ
  have h_le_562 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := reduced_matrix_inverse_identities p γ
    refine ⟨nonzero_vector_perm _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, nonzero_vector_perm, Equiv.coe_fn_mk]
    rw [modular_torsion_coordinate_smul h_mem_374]
  have hsym := h_lt_508 (prime_complex_subring p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, h_le_3501 i n⟩) (Fact.out : p.Prime).pos h_le_562 (fun _ _ => Submodule.mem_top)
    (fun i τ => (h_loc_3863 i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (integral_of_prime_subring p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have scaled_root_bound : IsIntegral ℚ (F ⟨v, wed_100⟩ τ₀) := by
    refine integral_of_monic_eval_zero (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a)
      (fun n => ?_) ?_
    · by_cases hn : n ≤ Multiset.card s
      · rw [Multiset.prod_X_sub_C_coeff s hn]
        exact (isIntegral_one.neg.pow _).mul (hesymm _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact isIntegral_zero
    · refine Polynomial.isRoot_of_mem_roots ?_
      rw [Polynomial.roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hm : (valuation_exponent_1 k p : ℂ) ≠ 0 := by
    simp [valuation_exponent_1, (Fact.out : p.Prime).ne_zero]
  have h : modular_torsion_coordinate k p v τ₀ = ((valuation_exponent_1 k p : ℚ)⁻¹ : ℚ) • F ⟨v, wed_100⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact scaled_root_bound.smul _

private lemma finite_preimage_pow {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma exists_residue_pair_square_roots {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (blo_104 : modular_value_1 τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    residue_pair_modular_value p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = modular_torsion_coordinate 1 p a τ ∧ y₂ ^ 2 = modular_torsion_coordinate 1 p b τ ∧
        residue_pair_modular_value p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = modular_torsion_coordinate 2 p a τ ∧ y₂ ^ 3 = modular_torsion_coordinate 2 p b τ ∧
        residue_pair_modular_value p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have h_loc_24320 : upper_half_plane_value τ = (upper_half_plane_function τ ^ 3 - upper_half_plane_function_1 τ ^ 2) / 1728 := rfl
  have hR : residue_pair_modular_value p a b τ = (modular_torsion_value p a τ - modular_torsion_value p b τ) ^ 12 / upper_half_plane_value τ ^ 2 := rfl
  have h1 : modular_torsion_coordinate 1 p a τ = upper_half_plane_function τ ^ 2 * modular_torsion_value p a τ ^ 2 / upper_half_plane_value τ := rfl
  have h_loc_21736 : modular_torsion_coordinate 1 p b τ = upper_half_plane_function τ ^ 2 * modular_torsion_value p b τ ^ 2 / upper_half_plane_value τ := rfl
  have h2 : modular_torsion_coordinate 2 p a τ = upper_half_plane_function_1 τ * modular_torsion_value p a τ ^ 3 / upper_half_plane_value τ := rfl
  have h2' : modular_torsion_coordinate 2 p b τ = upper_half_plane_function_1 τ * modular_torsion_value p b τ ^ 3 / upper_half_plane_value τ := rfl
  have hJ' : upper_half_plane_function τ ^ 3 / upper_half_plane_value τ = c := blo_104
  generalize upper_half_plane_value τ = D at h_loc_24320 hR h1 h_loc_21736 h2 h2' hJ'
  generalize upper_half_plane_function τ = C₄ at h_loc_24320 h1 h_loc_21736 hJ'
  generalize upper_half_plane_function_1 τ = C₆ at h_loc_24320 h2 h2'
  generalize modular_torsion_value p a τ = xa at hR h1 h2
  generalize modular_torsion_value p b τ = filtration_height_data at hR h_loc_21736 h2'
  rw [hR, h1, h_loc_21736, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have h_loc_13704 : C₄ = 0 := by simpa [hD] using hJ'
    have h_loc_16794 : C₆ ^ 2 = -1728 * D := by
      rw [h_loc_24320, h_loc_13704]
      ring
    have h_ne_zero_525 : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination h_loc_16794 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD h_ne_zero_525
    right; right
    refine ⟨xa / s, filtration_height_data / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, h_loc_16794]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have h_loc_16794 : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * h_loc_24320 + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have h_loc_13704 : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => h_loc_13704 (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, filtration_height_data / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem exists_finite_algebraic_exceptional_set (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_lt_508 : number_field_condition) (blo_104 : modular_value_eq_discriminant) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), modular_torsion_coordinate k p a (γ • upper_half_plane_point c) ∈ S ∧
        residue_pair_modular_value p a b (γ • upper_half_plane_point c) ∈ S := by
  have hj : modular_discriminant (upper_half_plane_point c) = c := special_j_value hc
  have h_le_1637 : IsIntegral ℚ (modular_discriminant (upper_half_plane_point c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (modular_torsion_coordinate k p v (upper_half_plane_point c)) :=
    is_integral_modular_torsion_coordinate h_mem_374 h_le_3977 h_lt_508 p h_le_1637
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    modular_torsion_coordinate q.1 p q.2 (upper_half_plane_point c) with hV
  have h_loc_1837 : V.Finite := Set.finite_range _
  have h_ne_5 : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have h_mem_705 : ∀ (γ : SL(2, ℤ)) k a, modular_torsion_coordinate k p a (γ • upper_half_plane_point c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (modular_torsion_coordinate_smul h_mem_374 k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((finite_preimage_pow h_loc_1837 hn).prod (finite_preimage_pow h_loc_1837 hn)).image _
  have h_loc_20039 : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((h_ne_5 _ hy₁).of_pow hn).sub ((h_ne_5 _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((h_loc_1837.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (h_ne_5 s hs).isAlgebraic
    · exact (h_loc_20039 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (h_loc_20039 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (h_mem_705 γ k a))), ?_⟩
    have h_mem_1880 : modular_value_1 (γ • upper_half_plane_point c) = c := by rw [blo_104, modular_discriminant_smul, hj]
    rcases exists_residue_pair_square_roots hc h_mem_1880 p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact h_mem_705 γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact h_mem_705 γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact h_mem_705 γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact h_mem_705 γ 2 b

theorem exists_subfield_extending_valuation {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (h_lt_1192 : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      extends_prime_valuation ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (h_lt_1192 s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have h_loc_3872 : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E h_loc_3872).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, h_monic_31, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, h_monic_31.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have h_loc_20689 : prime_lies_over W w := hQl.over.symm
  have he : 0 < prime_ideal_index_1 (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := prime_ideal_index_1 (F := L) W with h_arg_13085
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let prime_power_residue_family : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, h_loc_3872, prime_power_residue_family.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have exh_100 : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have h_loc_11950 : WithZero.log (W.valuation E (algebraMap L E x)) = -finite_place_order W (algebraMap L E x) := by
    simp [finite_place_order]
  rw [exh_100, h_loc_11950, finite_place_order_map h_loc_20689 x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end Corollaries_1
