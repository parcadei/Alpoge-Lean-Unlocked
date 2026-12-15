module

public import P.GaloisInfinitePlace_M35235
public import P.ExistsBoundedQuotientFamily_M07518

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def masked_permutation_bound (h : MaskedCoefficientBounds L) (extension_set_of_finset c : ℝ) (cp : LocallyPermutationInducedMap h.toExt) : Prop :=
  ∀ (p : PadicComplexValuation L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, isi_100 (exi_148 (ℓ i).1) ≤ o ∧ isi_100 (exi_148 (ℓ i).2) ≤ o) →
    (∀ i, isi_100 (ℓ i).1 ≤ ρ / 2 ∧ isi_100 (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → extension_set_of_finset ≤ Real.exp E →
    ∃ S : EquivariantResidueModel h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (WeightReflectionOrbit h.toExt ℓ o) A ρ (c * extension_set_of_finset * ρ ^ 2 * o)

theorem exists_masked_coefficient_constant (hR : galois_number_field_condition_5 L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ),
    EquivariantRadialContraction h extension_set_of_finset m0 → ∃ cp : LocallyPermutationInducedMap h.toExt, masked_permutation_bound h extension_set_of_finset c cp := hR

theorem indep_of_subset_of_le {h : MaskedCoefficientBounds L} {cp : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} {S : EquivariantResidueModel h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have h_le_5859 : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.ske_100 y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz wed_100 hap
    exact (hI.uniform_test_estimate y u (hsub hy) z v hz wed_100 hap).trans h_le_5859
  · intro y u hy z v hz wed_100 hap
    exact (hI.drop y u (hsub hy) z v hz wed_100 hap).trans h_le_5859
  · intro y u hy z v hz wed_100 hap
    linarith [hI.sub y u (hsub hy) z v hz wed_100 hap]
  · intro y u hy z v hz wed_100 hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz wed_100 hap o ho hr]

theorem exists_equivariant_residue_model {h : MaskedCoefficientBounds L} {extension_set_of_finset c : ℝ} {cp : LocallyPermutationInducedMap h.toExt} (hs : masked_permutation_bound h extension_set_of_finset c cp) (p : PadicComplexValuation L) :
    Nonempty (EquivariantResidueModel h cp p) := by
  have double_block_equiv_1 : (2 : ℝ) ≤ max 2 extension_set_of_finset + 2 := by have := le_max_left (2 : ℝ) extension_set_of_finset; linarith
  have h_loc_1940 : (0 : ℝ) ≤ max 2 extension_set_of_finset + 2 := by linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : max 2 extension_set_of_finset + 2 + 1 ≤ Real.exp (max 2 extension_set_of_finset + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 extension_set_of_finset + 2) := Real.one_le_exp h_loc_1940
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 extension_set_of_finset + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) double_block_equiv_1
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) extension_set_of_finset])
  exact ⟨S⟩

theorem padic_ball_estimate {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {nat_matrix_to_real : ℕ} {B' : ℝ} (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B') {c : ℝ}
    (hc : 1 ≤ c) {cp : LocallyPermutationInducedMap w.toExt} (hs : masked_permutation_bound w.toMaskedCoefficientBounds w.extension_set_of_finset c cp) (p : PadicComplexValuation L) (g : FiniteSetWithZeroAndFinset) (Z : ℝ)
    (hcR : 4 ≤ nat_matrix_to_real) (h_loc_22419 : (nat_matrix_to_real : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ nat_matrix_to_real)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.ball_scale_condition nat_matrix_to_real sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (h_loc_3018 : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (extension_size_le : w.extension_set_of_finset ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (finite_ball_pairs ℛ g) (g.β * Z).toNNReal sc.T (c * max w.extension_set_of_finset 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.exists_bounded_quotient_family ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_lt_117 : (0 : ℝ) < sc.T ^ nat_matrix_to_real := by positivity
  have he1 : sc.e * sc.T ^ nat_matrix_to_real = 1 := by rw [he]; exact inv_mul_cancel₀ h_lt_117.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ nat_matrix_to_real := pow_le_pow_right₀ pol_110 hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ nat_matrix_to_real := by
    have h_loc_24111 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos adj_101 3).le
    nlinarith [pow_pos adj_101 3]
  have continuous_matrix_eq_2 : sc.T ≤ sc.T ^ 5 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_397 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_8700 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_5264 : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have h_le_8337 : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ adj_101]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ nat_matrix_to_real := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have h_le_1878 : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ pol_110
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ nat_matrix_to_real := by
      rw [inv_le_comm₀ ho h_lt_117, ← he]
      nlinarith [mul_le_mul_of_nonneg_left polynomial_relation_iff he0.le]
    have h_le_7712 : sc.T ^ nat_matrix_to_real ≤ Real.exp (sc.T ^ 5) := by
      have h_loc_17865 : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ nat_matrix_to_real ≤ Real.exp sc.T ^ nat_matrix_to_real := pow_le_pow_left₀ adj_101.le h_loc_17865 nat_matrix_to_real
        _ = Real.exp (nat_matrix_to_real * sc.T) := (Real.exp_nat_mul sc.T nat_matrix_to_real).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right h_loc_22419 adj_101.le
          nlinarith
    exact hinv.trans h_le_7712
  have h_le_2680 : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_le_2680]; exact hA) (by linarith) ho h_le_8337
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr h_le_397)) hG hG (by rw [h_le_2680]; exact h_loc_3018) (by linarith) h_le_1878 extension_size_le
  have hsub : finite_ball_pairs ℛ g ⊆ WeightReflectionOrbit w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.extension_set_of_finset * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.extension_set_of_finset 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, indep_of_subset_of_le hI hsub hγ⟩

end ExtendedRiemannHypothesis_1.GaloisIntegers
