module
public import P.PolynomialBoundSpec_M16620
public import P.LogParameterIntegrality_M95130
import P.ExistsHomogeneousSubstitution_M39334
import P.FiniteValuationLtOne_M38485
import P.NumberFieldStructureAssertion_M73820

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1 Height

def number_field_bound_spec_1 (F : Type) [Field F] [NumberField F] (T : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℤ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) (e H M s : ℕ),
    (∀ i, ((f i).map (Int.castRingHom ℚ)).Separable) →
    Pairwise (fun i j => IsCoprime ((f i).map (Int.castRingHom ℚ)) ((f j).map (Int.castRingHom ℚ))) →
    (∀ i, 1 ≤ m i) → (∀ i, m i ≤ M) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    ∑ i, (f i).natDegree ≤ e → (∀ i k, |(f i).coeff k| ≤ (H : ℤ)) →
    S.card ≤ s → (∀ v ∈ S, Ideal.absNorm v.asIdeal ≤ s) →
    ∀ x : F, (∀ i, aeval x ((f i).map (Int.castRingHom ℚ)) ≠ 0) →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
        v.valuation F (aeval x ((f i).map (Int.castRingHom ℚ))) = 1 ∨
          v.valuation F (aeval x ((f i).map (Int.castRingHom ℚ))) ≤ WithZero.exp (-(m i : ℤ))) →
      ht x ≤ T e H M s

def polynomial_part_aux_bound (C : ℕ → ℕ → ℕ → ℕ) (_d e H M s : ℕ) : ℕ :=
  2 * M.factorial * (s * s + e * (e + 1) ^ 2 * (H + 1) +
    ∑ k ∈ Finset.range (e + 1), C k ((2 * (e + 1) * (H + 1)) ^ e) (2 * M.factorial))

section Bounds

variable {F : Type} [Field F] [NumberField F]

private lemma log_norm_le_log_plus_inv {y : F} (hy : y ≠ 0) {m : ℕ}
    {v : HeightOneSpectrum (𝓞 F)}
    (wed_100 : v.valuation F y ≤ WithZero.exp (-(m : ℤ))) :
    (m : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ log⁺ (FinitePlace.mk v y⁻¹) := by
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hpos : 0 < FinitePlace.mk v y := FinitePlace.pos_iff.mpr hy
  have hle : FinitePlace.mk v y ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have h := (WithZeroMulInt.toNNReal_strictMono he).monotone wed_100
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at h
    have h' : ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation F y) : NNReal) : ℝ) ≤
        ((((Ideal.absNorm v.asIdeal : NNReal)) ^ (-(m : ℤ)) : NNReal) : ℝ) := by
      exact_mod_cast h
    simpa using h'
  have exh_100 : log (FinitePlace.mk v y) ≤ -(m : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    calc log (FinitePlace.mk v y) ≤ log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ))) :=
          log_le_log hpos hle
      _ = -(m : ℝ) * log (Ideal.absNorm v.asIdeal) := by rw [Real.log_zpow]; push_cast; ring
  rw [map_inv₀]
  calc (m : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ log (FinitePlace.mk v y)⁻¹ := by
        rw [Real.log_inv]; linarith
    _ ≤ log⁺ (FinitePlace.mk v y)⁻¹ := by rw [posLog_def]; exact le_max_right _ _

private lemma sum_log_norm_le_height_1 {y : F} (hy : y ≠ 0) {m : ℕ}
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v.valuation F y ≤ WithZero.exp (-(m : ℤ))) :
    (m : ℝ) * ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦ log⁺ (FinitePlace.mk v y⁻¹)
    with h_arg_10410
  have hg : (Function.support g).Finite := by
    have h := FinitePlace.hasFiniteMulSupport (K := F) (inv_ne_zero hy)
    refine (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn h).subset ?_
    intro v wed_100
    simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at wed_100 ⊢
    intro h1
    apply wed_100
    simp only [h_arg_10410]
    rw [show FinitePlace.mk v y⁻¹ = FinitePlace.equivHeightOneSpectrum.symm v y⁻¹ from rfl,
      h1, posLog_one]
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) = ∑ v ∈ T ∪ hg.toFinset, g v := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset g (by intro v wed_100; simp [wed_100])
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y⁻¹) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  have hsub : ∑ v ∈ T, g v ≤ ∑ v ∈ T ∪ hg.toFinset, g v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ posLog_nonneg
  have hT' : ∑ v ∈ T, (m : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ ∑ v ∈ T, g v :=
    Finset.sum_le_sum fun v wed_100 ↦ log_norm_le_log_plus_inv hy (hT v wed_100)
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq, hfin, Finset.mul_sum]
  linarith

private lemma sum_union_le_add {β : Type} [DecidableEq β] {g : β → ℝ} (hg : ∀ v, 0 ≤ g v)
    (s t : Finset β) : ∑ v ∈ s ∪ t, g v ≤ ∑ v ∈ s, g v + ∑ v ∈ t, g v := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := s ∩ t) fun v _ ↦ hg v]

private lemma valuation_aeval_int_le_one (g : ℤ[X]) {x : F} {v : HeightOneSpectrum (𝓞 F)}
    (hx : v.valuation F x ≤ 1) : v.valuation F (aeval x (g.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ ↦ ?_
  have hc : algebraMap ℚ F ((g.map (Int.castRingHom ℚ)).coeff i) = algebraMap (𝓞 F) F (g.coeff i) := by
    simp
  rw [Algebra.smul_def, map_mul, map_pow, hc]
  exact mul_le_one' (v.valuation_le_one _) (pow_le_one' hx i)

private lemma factorial_inv_le_degree_excess {ι : Type} [Fintype ι] (deg m : ι → ℕ) {M : ℕ} (hm : ∀ i, 1 ≤ m i)
    (hmM : ∀ i, m i ≤ M) (h : 2 < ∑ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ))) :
    1 / (M.factorial : ℝ) ≤ ∑ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ)) - 2 := by
  set L := M.factorial with h_arg_4416
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.factorial_pos M
  have h_loc_5629 : ∀ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ)) * L = ((deg i * (L - L / m i) : ℕ) : ℝ) := by
    intro i
    have hdvd : m i ∣ L := Nat.dvd_factorial (hm i) (hmM i)
    have hm0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
    rw [Nat.cast_mul, Nat.cast_sub (Nat.div_le_self _ _), Nat.cast_div hdvd hm0]
    ring
  set K := ∑ i, deg i * (L - L / m i) with h_arg_5142
  have hK : (∑ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ))) * L = K := by
    rw [Finset.sum_mul, h_arg_5142, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h_loc_5629 i
  have hlt : ((2 * L : ℕ) : ℝ) < K := by
    push_cast
    rw [← hK]
    exact mul_lt_mul_of_pos_right h hL
  have hle : ((2 * L + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hlt)
  push_cast at hle
  rw [div_le_iff₀ hL]
  linarith

end Bounds

theorem height_one_bound_of_finrank (F : Type) [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : separable_int_polynomial_estimate_condition F C) : number_field_bound_spec_1 F (polynomial_part_aux_bound C (Module.finrank ℚ F)) := by
  intro ι _ f m S e H M s hsep hcop hm hmM hsum he hH hSc hSn x hx0 hx
  classical
  have hg0 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal) :=
    fun v ↦ Real.log_natCast_nonneg _
  set φ := Int.castRingHom ℚ with hφ
  have h_loc_4258 : ∀ g : ℤ[X], (g.map φ).natDegree = g.natDegree := fun g ↦
    natDegree_map_eq_of_injective (RingHom.injective_int φ) g
  set d : ℝ := (finrank ℚ F : ℝ) with h_arg_11332
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by rw [h_arg_11332]; exact_mod_cast Module.finrank_pos
  have hd : 0 < d := by linarith
  have hm0 : ∀ i, (0 : ℝ) < m i := fun i ↦ by exact_mod_cast hm i
  have exists_weighted_homogeneous_monic_relation : ∀ i, (f i).natDegree ≤ e := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((f j).natDegree)) (Finset.mem_univ i)).trans he
  set J : Finset ι := Finset.univ.filter fun i ↦ 1 ≤ (f i).natDegree with blo_104
  have hJ1 : ∀ i ∈ J, 1 ≤ (f i).natDegree := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hout : ∀ i ∉ J, (f i).natDegree = 0 := fun i hi ↦ by
    simp only [blo_104, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    omega
  have h_mem_2535 : ∑ i ∈ J, (f i).natDegree = ∑ i, (f i).natDegree :=
    Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ hout i hi
  set P : ℤ[X] := ∏ i ∈ J, f i with hP
  have h_loc_6585 : P.map φ = ∏ i ∈ J, (f i).map φ := Polynomial.map_prod _ _ _
  have h_loc_23944 : (P.map φ).Separable := by
    rw [h_loc_6585]
    exact separable_prod' (fun i _ j _ hij ↦ hcop hij) fun i _ ↦ hsep i
  have eq_zero_of_rat_mul_integral : ∀ i, (f i).map φ ≠ 0 := fun i ↦ (hsep i).ne_zero
  have h_loc_9974 : P.natDegree = ∑ i, (f i).natDegree := by
    rw [← h_loc_4258, h_loc_6585, natDegree_prod _ _ fun i _ ↦ eq_zero_of_rat_mul_integral i]
    simp only [h_loc_4258]
    exact h_mem_2535
  have hPdeg : ((P.map φ).natDegree : ℝ) = ∑ i, ((f i).natDegree : ℝ) := by
    rw [h_loc_4258, h_loc_9974, Nat.cast_sum]
  set HP := (2 * (e + 1) * (H + 1)) ^ e with h_le_6846
  set n := 2 * M.factorial with hn
  have h_loc_22129 := h P h_loc_23944 HP n (abs_coeff_prod_le J f hJ1 (h_mem_2535.le.trans he) hH)
  have h_ne_zero_728 : aeval x (P.map φ) ≠ 0 := by
    rw [h_loc_6585, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx0 i
  have hC := h_loc_22129 x h_ne_zero_728
  have h_loc_23857 := fin_109 (F := F) x
  have int_109 : ∀ i, {v : HeightOneSpectrum (𝓞 F) | v ∉ S ∧ v.valuation F x ≤ 1 ∧
      v.valuation F (aeval x ((f i).map φ)) < 1}.Finite := fun i ↦
    (fin_111 (hx0 i)).subset fun v wed_100 ↦ wed_100.2.2
  set sZ : ι → Finset (HeightOneSpectrum (𝓞 F)) := fun i ↦ (int_109 i).toFinset with h_ne_zero_1119
  set U : Finset (HeightOneSpectrum (𝓞 F)) := h_loc_23857.toFinset ∪ S ∪ J.sup sZ with hU
  have hAU : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨
      v.valuation F (aeval x (P.map φ)) < 1} ⊆ U := by
    intro v wed_100
    simp only [Set.mem_ofPred_eq] at wed_100
    simp only [hU, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    by_cases h_loc_23654 : 1 < v.valuation F x
    · exact Or.inl (Or.inl (h_loc_23857.mem_toFinset.mpr h_loc_23654))
    by_cases h_mem_1658 : v ∈ S
    · exact Or.inl (Or.inr h_mem_1658)
    right
    have hvx : v.valuation F x ≤ 1 := not_lt.mp h_loc_23654
    have h_mem_1051 : v.valuation F (aeval x (P.map φ)) < 1 := wed_100.resolve_left h_loc_23654
    obtain ⟨i, h_loc_702, hi⟩ : ∃ i ∈ J, v.valuation F (aeval x ((f i).map φ)) < 1 := by
      by_contra eva_108
      push Not at eva_108
      have h1 : ∀ i ∈ J, v.valuation F (aeval x ((f i).map φ)) = 1 := fun i hi ↦
        le_antisymm (valuation_aeval_int_le_one (f i) hvx) (eva_108 i hi)
      rw [h_loc_6585, map_prod, map_prod, Finset.prod_congr rfl h1, Finset.prod_const_one] at h_mem_1051
      exact lt_irrefl _ h_mem_1051
    exact Finset.mem_sup.mpr ⟨i, h_loc_702, (int_109 i).mem_toFinset.mpr ⟨h_mem_1658, hvx, hi⟩⟩
  have h_finite_10 := U.finite_toSet.subset hAU
  have hA : (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x (P.map φ)) < 1),
      log (Ideal.absNorm v.asIdeal)) ≤ ∑ v ∈ U, log (Ideal.absNorm v.asIdeal) := by
    refine (finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) ↦
      log (Ideal.absNorm v.asIdeal)) h_finite_10).trans_le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 ↦ hAU (h_finite_10.mem_toFinset.mp wed_100))
      fun v _ _ ↦ hg0 v
  have h_le_3252 : ∑ v ∈ U, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ h_loc_23857.toFinset, log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) +
        ∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal) := by
    have h1 := sum_union_le_add hg0 (h_loc_23857.toFinset ∪ S) (J.sup sZ)
    have h2 := sum_union_le_add hg0 h_loc_23857.toFinset S
    have h3 := Finset.apply_sup_le_sum (f := fun s : Finset (HeightOneSpectrum (𝓞 F)) ↦
        ∑ v ∈ s, log (Ideal.absNorm v.asIdeal)) (by simp)
      (fun {s t} ↦ by rw [Finset.sup_eq_union]; exact sum_union_le_add hg0 s t)
      (s := sZ) J
    linarith
  have h_le_6007 : (∑ v ∈ h_loc_23857.toFinset, log (Ideal.absNorm v.asIdeal)) / d ≤ ht x := by
    have h := finite_place_log_norm_sum_le_height number_field_structure_assertion x
    exact (finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) ↦
      log (Ideal.absNorm v.asIdeal)) h_loc_23857 ▸ h)
  set CompatibleTorsionAction : ι → ℝ := fun i ↦ log ((((f i).natDegree + 1) ^ 2 * (H + 1) : ℕ) : ℝ) with hLc
  have h_le_452 : ∀ i, (∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d ≤
      ((f i).natDegree * ht x + CompatibleTorsionAction i) / m i := by
    intro i
    have hW := sum_log_norm_le_height_1 (hx0 i) (m := m i) (sZ i) fun v wed_100 ↦ by
      obtain ⟨h_mem_1658, hvx, hlt⟩ := (int_109 i).mem_toFinset.mp wed_100
      exact (hx v h_mem_1658 hvx i).resolve_left (ne_of_lt hlt)
    have h_loc_19600 : logHeight₁ (aeval x ((f i).map φ)) = d * ht (aeval x ((f i).map φ)) := by
      rw [ht, ← h_arg_11332]; field_simp
    have hci := height_eval_integer_polynomial_le (f i) (hH i) x
    have hle' : d * ht (aeval x ((f i).map φ)) ≤ d * ((f i).natDegree * ht x + CompatibleTorsionAction i) :=
      mul_le_mul_of_nonneg_left hci hd.le
    rw [div_le_div_iff₀ hd (hm0 i)]
    linarith
  have h_loc_10579 : projective_height_1 (P.map φ) x ≤ ht x + (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
      ∑ i ∈ J, ((f i).natDegree * ht x + CompatibleTorsionAction i) / m i := by
    rw [projective_height_1, ← h_arg_11332]
    have hs : (∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d ≤
        ∑ i ∈ J, ((f i).natDegree * ht x + CompatibleTorsionAction i) / m i := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ h_le_452 i
    calc _ ≤ (∑ v ∈ h_loc_23857.toFinset, log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) +
        ∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d :=
          div_le_div_of_nonneg_right (hA.trans h_le_3252) hd.le
      _ = (∑ v ∈ h_loc_23857.toFinset, log (Ideal.absNorm v.asIdeal)) / d +
          (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          (∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d := by ring
      _ ≤ _ := by linarith
  set X := ∑ i, ((f i).natDegree : ℝ) * (1 / (m i : ℝ)) with hX
  set Dg := ∑ i, ((f i).natDegree : ℝ) with h_loc_2606
  set η := ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) - 2 with h_arg_1263
  have h_loc_18441 : η = Dg - X - 2 := by
    rw [h_arg_1263, h_loc_2606, hX, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_le_3757 : ∑ i ∈ J, ((f i).natDegree : ℝ) * (1 / (m i : ℝ)) = X :=
    Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [hout i hi]
  set complex_integer_relation_submodule := ∑ i ∈ J, CompatibleTorsionAction i / (m i : ℝ) with h_arg_10267
  have hsplit : ∑ i ∈ J, ((f i).natDegree * ht x + CompatibleTorsionAction i) / m i = X * ht x + complex_integer_relation_submodule := by
    rw [← h_le_3757, Finset.sum_mul, h_arg_10267, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set A := (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d with h_arg_13123
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  set C' : ℝ := (C P.natDegree HP n : ℝ) with hC'
  have hlo_102 : (η - ε) * ht x ≤ A + complex_integer_relation_submodule + C' := by
    rw [hPdeg] at hC
    have h_loc_18965 : η * ht x = Dg * ht x - X * ht x - 2 * ht x := by rw [h_loc_18441]; ring
    have hε' : (Dg - 1 - ε) * ht x = Dg * ht x - ht x - ε * ht x := by ring
    have h_le_4691 : (η - ε) * ht x = η * ht x - ε * ht x := by ring
    linarith
  set L : ℝ := (M.factorial : ℝ) with h_arg_4416
  have hL : 0 < L := by rw [h_arg_4416]; exact_mod_cast Nat.factorial_pos M
  have h_le_3447 : 1 / L ≤ η := factorial_inv_le_degree_excess (fun i ↦ (f i).natDegree) m hm hmM hsum
  have h_lt_598 : ε ≤ 1 / (2 * L) := by
    rw [hε, hn]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have weight_difference_bound : 1 / (2 * L) ≤ η - ε := by
    have : 1 / L - 1 / (2 * L) = 1 / (2 * L) := by field_simp; ring
    linarith
  have h_loc_23078 : A ≤ (s : ℝ) * s := by
    have h1 : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ ∑ v ∈ S, (s : ℝ) :=
      Finset.sum_le_sum fun v wed_100 ↦
        (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hSn v wed_100)
    have h2 : ∑ v ∈ S, (s : ℝ) ≤ (s : ℝ) * s := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (Nat.cast_nonneg _)
    exact (div_le_self (Finset.sum_nonneg fun v _ ↦ hg0 v) exists_normalized_moment_derivative).trans (h1.trans h2)
  have h_le_7739 : complex_integer_relation_submodule ≤ (e : ℝ) * (((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1)) := by
    have h_le_2946 : J.card ≤ e := by
      calc J.card = ∑ i ∈ J, 1 := Finset.card_eq_sum_ones J
        _ ≤ ∑ i ∈ J, (f i).natDegree := Finset.sum_le_sum hJ1
        _ ≤ e := h_mem_2535.le.trans he
    have h_loc_5629 : ∀ i ∈ J, CompatibleTorsionAction i / (m i : ℝ) ≤ ((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1) := by
      intro i _
      have h_lt_325 : 0 ≤ CompatibleTorsionAction i := Real.log_natCast_nonneg _
      have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast hm i
      refine (div_le_self h_lt_325 hm1).trans ((Real.log_le_self (Nat.cast_nonneg _)).trans ?_)
      push_cast
      have : ((f i).natDegree : ℝ) ≤ e := by exact_mod_cast exists_weighted_homogeneous_monic_relation i
      gcongr
    calc complex_integer_relation_submodule ≤ ∑ i ∈ J, ((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1) := Finset.sum_le_sum h_loc_5629
      _ = J.card * (((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_2946) (by positivity)
  have h_le_6409 : C' ≤ ∑ k ∈ Finset.range (e + 1), (C k HP n : ℝ) := by
    rw [hC']
    exact Finset.single_le_sum (f := fun k ↦ (C k HP n : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (h_loc_9974 ▸ he)))
  have h_le_6442 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hfin : ht x / (2 * L) ≤ (s : ℝ) * s + (e : ℝ) * (((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1)) +
      ∑ k ∈ Finset.range (e + 1), (C k HP n : ℝ) := by
    calc ht x / (2 * L) = 1 / (2 * L) * ht x := by ring
      _ ≤ (η - ε) * ht x := mul_le_mul_of_nonneg_right weight_difference_bound h_le_6442
      _ ≤ _ := by linarith
  rw [div_le_iff₀ (by positivity)] at hfin
  simp only [polynomial_part_aux_bound]
  push_cast
  linarith

theorem height_one_condition_of_bound (F : Type) [Field F] [NumberField F] {T : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : number_field_bound_spec_1 F T) : finite_points_of_valuation_constraints F := by
  intro ι _ f m S hsep hcop hm hsum
  classical
  set φ := Int.castRingHom ℚ with hφ
  have hnorm : ∀ i, ∃ g : ℤ[X], ∃ b : ℤ, b ≠ 0 ∧ g.map φ = Polynomial.C (b : ℚ) * f i := by
    intro i
    obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (f i)
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (f i), b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [hφ, ← algebraMap_int_eq, hg, zsmul_eq_mul, ← map_intCast (Polynomial.C : ℚ →+* ℚ[X])]
  choose g b analytic_polynomial_condition_of_special_linear hg using hnorm
  have h_mem_1359 : ∀ i, IsUnit (Polynomial.C (b i : ℚ)) := fun i ↦
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (analytic_polynomial_condition_of_special_linear i)))
  have h_le_1675 : ∀ i, (g i).natDegree = (f i).natDegree := fun i ↦ by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int φ), hg i,
      natDegree_C_mul (Int.cast_ne_zero.mpr (analytic_polynomial_condition_of_special_linear i))]
  set N : ℕ := ∏ i, (b i).natAbs with hN
  have lie_103 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (analytic_polynomial_condition_of_special_linear i)
  have h_loc_9509 := finite_places_containing_nat (F := F) lie_103
  set S' := S ∪ h_loc_9509.toFinset with hS'
  have hbv : ∀ v ∉ S', ∀ i, v.valuation F (algebraMap ℚ F (b i : ℚ)) = 1 := by
    intro v wed_100 i
    have h_le_8635 : (N : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ wed_100 (Finset.mem_union_right _ (by simpa using hmem))
    have hdvd : (b i : ℤ) ∣ (N : ℤ) := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem (fun j ↦ (b j).natAbs) (Finset.mem_univ i)))
    have hnot : ((b i : ℤ) : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ h_le_8635 <| by
      obtain ⟨k, hk⟩ := hdvd
      have : ((N : ℤ) : 𝓞 F) = (b i : 𝓞 F) * (k : 𝓞 F) := by rw [hk]; push_cast; ring
      rw [Int.cast_natCast] at this
      rw [this]
      exact v.asIdeal.mul_mem_right _ hmem
    have e : algebraMap ℚ F (b i : ℚ) = algebraMap (𝓞 F) F (b i : 𝓞 F) := by simp
    rw [e]
    exact v.valuation_eq_one_iff_notMem.2 hnot
  have com_102 : ∀ (x : F) i, aeval x ((g i).map φ) = algebraMap ℚ F (b i : ℚ) * aeval x (f i) := by
    intro x i
    rw [hg i, map_mul, aeval_C]
  set e := ∑ i, (g i).natDegree with he
  set H := ∑ i, ∑ k ∈ (g i).support, ((g i).coeff k).natAbs with hH
  set M := Finset.univ.sup m with hM
  set s := S'.card + ∑ v ∈ S', Ideal.absNorm v.asIdeal with hs
  have h_loc_16179 : ∀ i k, |(g i).coeff k| ≤ (H : ℤ) := by
    intro i k
    by_cases hk : k ∈ (g i).support
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.single_le_sum (f := fun k ↦ ((g i).coeff k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hk).trans (Finset.single_le_sum
          (f := fun i ↦ ∑ k ∈ (g i).support, ((g i).coeff k).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]
      exact Nat.cast_nonneg _
  have hbound : ∀ x : F, (∀ i, aeval x (f i) ≠ 0) →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
        v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))) →
      ht x ≤ T e H M s := by
    intro x hx0 hx
    have hSc : S'.card ≤ s := Nat.le_add_right _ _
    have hSn : ∀ v ∈ S', Ideal.absNorm v.asIdeal ≤ s := fun v wed_100 ↦
      (Finset.single_le_sum (f := fun w : HeightOneSpectrum (𝓞 F) ↦ Ideal.absNorm w.asIdeal)
        (fun _ _ ↦ Nat.zero_le _) wed_100).trans (Nat.le_add_left _ _)
    have hmM : ∀ i, m i ≤ M := fun i ↦ Finset.le_sup (f := m) (Finset.mem_univ i)
    refine h ι g m S' e H M s (fun i ↦ ?_) (fun i j hij ↦ ?_) hm hmM ?_ le_rfl h_loc_16179 hSc hSn x
      (fun i ↦ ?_) ?_
    · rw [← hφ, hg i]
      exact Polynomial.Separable.unit_mul (h_mem_1359 i) (hsep i)
    · show IsCoprime ((g i).map (Int.castRingHom ℚ)) ((g j).map (Int.castRingHom ℚ))
      rw [← hφ, hg i, hg j]
      exact (isCoprime_mul_units_left (h_mem_1359 i) (h_mem_1359 j) _ _).mpr (hcop hij)
    · simp only [h_le_1675]
      exact hsum
    · rw [← hφ, com_102]
      exact mul_ne_zero (by simpa using analytic_polynomial_condition_of_special_linear i) (hx0 i)
    · intro v wed_100 hvx i
      rw [← hφ, com_102, map_mul, hbv v wed_100 i, one_mul]
      exact hx v (fun h_mem_1658 ↦ wed_100 (Finset.mem_union_left _ h_mem_1658)) hvx i
  have hP0 : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hsep i).ne_zero
  set d : ℝ := (finrank ℚ F : ℝ) with h_arg_11332
  have hd : 0 < d := by rw [h_arg_11332]; exact_mod_cast Module.finrank_pos
  refine (((∏ i, f i).rootSet F).toFinite.union
    (NumberField.finite_setOfPred_logHeight₁_le F (d * T e H M s))).subset ?_
  intro x hx
  by_cases h0 : ∃ i, aeval x (f i) = 0
  · obtain ⟨i, hi⟩ := h0
    exact Or.inl (mem_rootSet.mpr ⟨hP0, by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi⟩)
  · push Not at h0
    right
    have hx' := hbound x h0 hx
    show logHeight₁ x ≤ d * T e H M s
    have h_le_2154 : logHeight₁ x = d * ht x := by rw [ht, ← h_arg_11332]; field_simp
    rw [h_le_2154]
    exact mul_le_mul_of_nonneg_left hx' hd.le

private lemma computable_factorial_1 : Computable Nat.factorial := by
  refine (Computable.nat_rec (h := fun (_ : ℕ) (q : ℕ × ℕ) ↦ (q.1 + 1) * q.2) Computable.id
    (Computable.const 1) ?_).of_eq fun a ↦ ?_
  · exact (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to_comp.to₂
  · induction a with
    | zero => rfl
    | succ k ih =>
      rw [Nat.factorial_succ, ← ih]
      rfl

private lemma computable_polynomial_part_pow : Computable₂ fun a b : ℕ ↦ a ^ b := by
  refine (Computable.nat_rec (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ q.2 * p.1) Computable.snd
    (Computable.const 1) ?_).of_eq fun p ↦ ?_
  · exact (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).to_comp.to₂
  · induction p.2 with
    | zero => rfl
    | succ k ih =>
      simp only at ih ⊢
      rw [pow_succ, ← ih]

private lemma computable_sum_range_3 {α : Type} [Primcodable α] {u : α → ℕ → ℕ} {b : α → ℕ}
    (hu : Computable₂ u) (hb : Computable b) :
    Computable fun a ↦ ∑ k ∈ Finset.range (b a), u a k := by
  refine (Computable.nat_rec (h := fun a (q : ℕ × ℕ) ↦ q.2 + u a q.1) hb (Computable.const 0)
    ?_).of_eq fun a ↦ ?_
  · exact (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hu.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  · induction b a with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_fixed_degree_bound {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ ↦ C p.1 p.2.1 p.2.2)
    (d : ℕ) : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ polynomial_part_aux_bound C d p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have log_height_add_le_of_finrank_le := Primrec.nat_add.to_comp
  have hmul := Primrec.nat_mul.to_comp
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hs : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have he1 : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 + 1 := log_height_add_le_of_finrank_le.comp he (Computable.const 1)
  have hle_101 : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 + 1 := log_height_add_le_of_finrank_le.comp hH (Computable.const 1)
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ 2 * p.2.2.1.factorial :=
    hmul.comp (Computable.const 2) (computable_factorial_1.comp hM)
  have h_le_6846 : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ (2 * (p.1 + 1) * (p.2.1 + 1)) ^ p.1 :=
    computable_polynomial_part_pow.comp (hmul.comp (hmul.comp (Computable.const 2) he1) hle_101) he
  have hu : Computable₂ fun (p : ℕ × ℕ × ℕ × ℕ) (k : ℕ) ↦
      C k ((2 * (p.1 + 1) * (p.2.1 + 1)) ^ p.1) (2 * p.2.2.1.factorial) :=
    (hC.comp (Computable.snd.pair ((h_le_6846.comp Computable.fst).pair (hn.comp Computable.fst)))).to₂
  have hsum := computable_sum_range_3 hu he1
  have hss : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 * p.2.2.2 := hmul.comp hs hs
  have hmid : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 * (p.1 + 1) ^ 2 * (p.2.1 + 1) :=
    hmul.comp (hmul.comp he (computable_polynomial_part_pow.comp he1 (Computable.const 2))) hle_101
  exact hmul.comp hn (log_height_add_le_of_finrank_le.comp (log_height_add_le_of_finrank_le.comp hss hmid) hsum)

end Corollaries_1
