module
public import P.ResidueCongrMul_M67886
import P.EffectiveFormBoundMono_M95256

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Finset

namespace NumberFieldAbsoluteValue_4
variable {F : Type} [Field F]
lemma ultrascale_sqrt_bound (h_loc_12207 : iterate_and_jump_growth_laws) {G G' : ℕ → ℕ} (h_le_8207 : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let height_one_prime_weight := G g''
    2 ^ height_one_prime_weight * (4 * D₁).factorial ^ height_one_prime_weight ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      dimension_bound_1^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' height_one_prime_weight
  obtain ⟨hlt, -, -, hmono, exists_square_parameter_configuration, h_loc_102, -⟩ := h_loc_12207 G h_le_8207.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (exists_square_parameter_configuration _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (exists_square_parameter_configuration _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (exists_square_parameter_configuration _ b _ _ hx hy).2.2.1
  have neg_eq_of_pairing_le_neg_two : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (exists_square_parameter_configuration _ b _ _ hx hx).2.2.2.1
  have h_le_3058 : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (exists_square_parameter_configuration _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (exists_square_parameter_configuration _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (h_le_8207.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have h_loc_18716 : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_loc_102 b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have val_151 : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (neg_eq_of_pairing_le_neg_two hc0) val_151)
  have h_le_4764 : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have h_loc_8654 : D₀ ≤ G^[4] b := app' h_le_4764
  have h_le_2005 : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) h_loc_8654
  have h_le_6526 : D₁ ≤ G^[6] b := app' h_le_2005
  have h_lt_1280 : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (h_loc_18716 n hn) (by norm_num)
  have h_le_3966 : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (h_lt_1280 4 (by norm_num)) h_le_6526
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (h_lt_1280 2 (by norm_num)) (by norm_num))
  have coefficient_norm_4 : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (h_lt_1280 1 (by norm_num)) (by norm_num))
  have h_finite_79 : (4 * D₁).factorial ≤ G^[8] b := h_le_3058 hL
  have h_le_7565 : D₁.factorial ≤ G^[7] b := h_le_3058 h_le_6526
  have h_le_767 : D₁.factorial ^ 2 ≤ G^[8] b := pow' h_le_7565 (up (h_lt_1280 2 (by norm_num)) (by norm_num))
  have h_le_3451 : G (g + D₁) ≤ G^[8] b := app' (add' h_le_3966 h_le_6526)
  have h_le_185 : D₁ ^ 2 ≤ G^[7] b := pow' h_le_6526 (h_lt_1280 2 (by norm_num))
  have h_le_5285 : D₁ ^ 2 + 1 ≤ G^[8] b := add' h_le_185 (up (h_lt_1280 1 (by norm_num)) (by norm_num))
  have h_le_204 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up h_le_767 (by norm_num)) (add' (up h_le_3451 (by norm_num)) (mul' h_le_5285 (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' h_le_3966 (h_lt_1280 1 (by norm_num))) (add' h_le_6526 (h_lt_1280 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (h_loc_18716 2 (by norm_num)) hg3
  have h_loc_24954 : g'' ≤ G^[14] b :=
    add' (add' (add' (up h_le_767 (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up h_le_204 (by norm_num))
  have h_ne_zero_180 : height_one_prime_weight ≤ G^[15] b := app' h_loc_24954
  have hN : 2 ^ height_one_prime_weight * (4 * D₁).factorial ^ height_one_prime_weight ≤ G^[17] b := mul' (up (neg_eq_of_pairing_le_neg_two h_ne_zero_180) le_rfl) (pow' (up h_finite_79 (by norm_num)) h_ne_zero_180)
  have h_le_422 : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (h_loc_18716 3 (by norm_num)) hg3) (up (h_loc_18716 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up h_le_422 (by norm_num)) h2g) (up (h_loc_18716 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_le_5285 (up hg (by norm_num))
    have h_le_5449 : g ^ 2 ≤ G^[4] b := pow' hg3 (h_loc_18716 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up h_le_5449 (by norm_num)))
      (up (h_loc_18716 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → dimension_bound_1 x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold dimension_bound_1
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (h_loc_18716 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (h_loc_18716 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (h_loc_18716 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up h_le_422 (by norm_num)) (h_loc_18716 1 (by norm_num))
    have r1 : dimension_bound_1 (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : dimension_bound_1 (dimension_bound_1 (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have add_le_mul_add_div : dimension_bound_1 (dimension_bound_1 (dimension_bound_1 (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have mul_pow_add_sq_le : dimension_bound_1 (dimension_bound_1 (dimension_bound_1 (dimension_bound_1 (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) add_le_mul_add_div
    have hR : dimension_bound_1^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact mul_pow_add_sq_le
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up h_le_422 (by norm_num)) (up hL (by norm_num))) (up (h_loc_18716 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have h_mem_1849 : 4 * D₁ + 1 ≤ G^[16] b := up coefficient_norm_4 (by norm_num)
    have hP1 : dimension_bound_1^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR h_mem_1849
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up h_le_3451 (by norm_num)) (up h2g (by norm_num))) (up (h_loc_18716 1 (by norm_num)) (by norm_num))
  · have h_mem_12 : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) h_le_185
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_le_5285 (up hg (by norm_num))
    have combine_arithmetic_bounds : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (h_loc_18716 1 (by norm_num)) (by norm_num)) h_mem_12) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (h_loc_18716 1 (by norm_num)))
    exact add' (add' (mul' (up h_le_767 (by norm_num)) combine_arithmetic_bounds) (up hgg (by norm_num)))
      (up (h_loc_18716 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (h_le_8207.2 g)

lemma coordinate_sub_ne_zero {k K ι : Type} [Field k] [Field K] [Algebra k K] (h_loc_9608 : absolute_value_valuation_compatibility_13) (𝓑 : Med_100 k K)
    [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D ι) {i l : ι} (intermediate_valuation_condition_holds_2 : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have dif_105 := h_loc_9608 k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at dif_105
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at dif_105
  rw [map_one, map_one, one_mul, mul_one] at dif_105
  intro h
  apply dif_105
  linear_combination -h

lemma embedded_basis_matrix {k K M : Type} [Field k] [Field K] [Algebra k K] (h_loc_9608 : absolute_value_valuation_compatibility_13) (h_mem_2241 : reduced_period_basis_and_differential_laws)
    [CharZero k] (𝓑 : Med_100 k K) [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := h_loc_9608 k K 𝓑.D (𝓑.sta_100 ⊕ M) 𝓑.sta_100 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (h_mem_2241 k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma modular_branch_estimate {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K}
    (ModularBranchData : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (matrix_transform_complexity : FieldValuedPoint ModularBranchData.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.sta_100 ≤ g) :
    (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold standard_monomial_family
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma homogeneous_support_card_le {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have exists_weighted_homogeneous_monic_relation : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← exists_weighted_homogeneous_monic_relation]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma homogeneous_eval_smul_2 (h_loc_17575 : bombieri_lang_height_conjecture_1) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (transform_lift_condition_1 : MvPolynomial A F) {d : ℕ} (hH : transform_lift_condition_1.IsHomogeneous d)
    (W : τ → L) (coefficient_ring_hom : A → τ) (comp_inclusion_injective : (A →₀ ℕ) → τ) (hs : ∀ a, W (coefficient_ring_hom a) = x (s a))
    (hc : ∀ β ∈ transform_lift_condition_1.support, W (comp_inclusion_injective β) = x (algebraMap F K (transform_lift_condition_1.coeff β))) (p : ℕ) :
    Quo_100 (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s transform_lift_condition_1) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (comp_inclusion_injective β) * ∏ a ∈ β.support, MvPolynomial.X (coefficient_ring_hom a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ transform_lift_condition_1.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → Bounded_1 g Q → Bounded_1 g' Q :=
    fun hg hQ => (h_loc_17575 τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, Bounded_1 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (h_loc_17575 τ τ 0 0 0 0).2.2.1
  have h_loc_5629 : ∀ β ∈ transform_lift_condition_1.support, Bounded_1 (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have h_loc_17078 : ∀ a, β a ≤ d := by
      intro a
      have exists_weighted_homogeneous_monic_relation : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← exists_weighted_homogeneous_monic_relation]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have ten_101 : ∀ a ∈ β.support, Bounded_1 d (MvPolynomial.X (coefficient_ring_hom a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (h_loc_17575 τ τ 1 0 (MvPolynomial.X (coefficient_ring_hom a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using h_loc_17078 a) this
    have height_bound_prod := ((h_loc_17575 τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (coefficient_ring_hom a) ^ β a) ten_101).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (h_loc_17575 τ τ 1 (Fintype.card A * d) (MvPolynomial.X (comp_inclusion_injective β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard height_bound_prod)
  have hP0 : Bounded_1 g₀ P0 := by
    have h := ((h_loc_17575 τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 transform_lift_condition_1.support term
      h_loc_5629).1
    exact hmono (by have := homogeneous_support_card_le hH; omega) h
  refine ⟨P0 ^ p, 1, (h_loc_17575 τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (h_loc_17575 τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma formal_series_relation_aeval_and_value (hV : ded_100) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : poi_100 F K)
    {A : Type} (v : A → K) (wed_100 : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      value_1 O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => value_1 O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, wed_100 a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (wed_100 a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma valuation_bound_of_curve_expansion {L : Type} [Field L] (z : FieldValuedPoint L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [FieldValuedPoint.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma homogeneous_line_restriction {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    map_of_equiv_add_smul (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold map_of_equiv_add_smul
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma coeff_line_restriction {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (map_of_equiv_add_smul (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [homogeneous_line_restriction v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma compatible_point_evaluation_bound (hV : ded_100) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K}
    {q : 𝓑.sta_100 → poi_100 F K} {M : Type} [DecidableEq M] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)} {z : FieldValuedPoint P.L F}
    {x : M → poi_100 F K} (hz : CompatiblePointEvaluation P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (transform_lift_condition_1 : MvPolynomial 𝓑.sta_100 F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s transform_lift_condition_1) ^ p) =
      MvPolynomial.aeval (fun a => z.val (exi_110 P (.inr i) a)) transform_lift_condition_1 ^ p := by
  obtain ⟨hmem, com_102⟩ := formal_series_relation_aeval_and_value hV (x i) 𝓑.s hs transform_lift_condition_1
  have h1 := hz.mem (.inr i) _ hmem
  have wed_100 : ∀ a, z.val (exi_110 P (.inr i) a) = value_1 (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [valuation_bound_of_curve_expansion z h1.1, h1.2]
  simp only [Sum.elim_inr] at com_102 ⊢
  rw [com_102]
  simp_rw [wed_100]

lemma integral_point_evaluation (hV : ded_100) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : Med_100 F K} {q : 𝓑.sta_100 → poi_100 F K} {M : Type} [DecidableEq M] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)}
    {z : FieldValuedPoint P.L F} {x : M → poi_100 F K} (hz : CompatiblePointEvaluation P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {transform_lift_condition_1 : MvPolynomial 𝓑.sta_100 F} {d : ℕ} (hH : transform_lift_condition_1.IsHomogeneous d) (hc : ∀ β, w (transform_lift_condition_1.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (wed_100 : ∀ a, w (z.val (exi_110 P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s transform_lift_condition_1) ^ p)) ≤ μ ^ (d * p) := by
  rw [compatible_point_evaluation_bound hV hz i hs transform_lift_condition_1 p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (abs_eval_le_of_coeff_le_one w hna hH hc hμ wed_100) p

lemma homogeneous_filtration_bound [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : WeightedRingFiltration F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {transform_lift_condition_1 : MvPolynomial A F} {d p : ℕ} (hH : transform_lift_condition_1.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (h_loc_19563 : ∀ β : Unit →₀ ℕ, (map_of_equiv_add_smul (fun _ : Unit => v) (transform_lift_condition_1 ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v transform_lift_condition_1 ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (transform_lift_condition_1 ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (h_loc_19563 (Finsupp.single () (d * p)))
  rw [coeff_line_restriction v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma ht_nonneg [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma ht_zero [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma submodule_limit_model_aeval {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    SubmoduleLimitModel F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [ht_zero] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [ht_zero] using hH
  · simp

lemma limit_model_pow_mul {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : SubmoduleLimitModel F t y g H f) (j : ℕ) : SubmoduleLimitModel F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, h_le_2249.trans (Nat.le_add_right _ _),
    fun i n => ?_, h_ne_zero_85, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact h_loc_8034 i _
    · simpa [ht_zero] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma quot_of_size_of_bounded_aeval {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : Bounded_1 g Q) : Quo_100 g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma det_mem_and_map_1 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : FieldValuedPoint L F) (InvolutionPreservingRepresentation : Matrix ι ι L)
    (h : ∀ b c, InvolutionPreservingRepresentation b c ∈ z.A) : InvolutionPreservingRepresentation.det ∈ z.A ∧ z.val InvolutionPreservingRepresentation.det = (InvolutionPreservingRepresentation.map z.val).det := by
  set bounded_coordinate_condition : Matrix ι ι z.A := fun b c => ⟨InvolutionPreservingRepresentation b c, h b c⟩ with h_loc_5860
  have h1 : InvolutionPreservingRepresentation = bounded_coordinate_condition.map z.A.subtype := by ext b c; rfl
  have h2 : InvolutionPreservingRepresentation.map z.val = bounded_coordinate_condition.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, FieldValuedPoint.val, h b c, ↓reduceDIte, h_loc_5860]
    rfl
  have dif_105 : InvolutionPreservingRepresentation.det = z.A.subtype bounded_coordinate_condition.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [dif_105]; exact (bounded_coordinate_condition.det).2, ?_⟩
  rw [h2, ← (show z.φ bounded_coordinate_condition.det = (bounded_coordinate_condition.map z.φ).det from RingHom.map_det z.φ bounded_coordinate_condition), dif_105]
  have hm : z.A.subtype bounded_coordinate_condition.det ∈ z.A := (bounded_coordinate_condition.det).2
  simp only [FieldValuedPoint.val, hm, ↓reduceDIte]
  rfl

lemma val_sub_1 {L : Type} [Field L] (z : FieldValuedPoint L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [FieldValuedPoint.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma ht_add_le_add_log_two [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [exists_ring_maps_with_nilpotent_images] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma height_nat_cast_1 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := ht_add_le_add_log_two (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma height_neg_2 [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma limit_model_sub_const {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : SubmoduleLimitModel F t y 1 Hc (t - algebraMap F K c) := by
  have h_loc_1738 : 0 ≤ Hc := (ht_nonneg c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine submodule_limit_model_aeval t y h_loc_1738 _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using h_loc_1738
  · simpa [height_neg_2] using hc
  · simpa [ht_zero] using h_loc_1738

lemma submodule_limit_of_constant {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : SubmoduleLimitModel F t y 0 Hc (algebraMap F K c) := by
  have h_loc_1738 : 0 ≤ Hc := (ht_nonneg c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine submodule_limit_model_aeval t y h_loc_1738 _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [ht_zero] using h_loc_1738

lemma le_scaled_one_add {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma le_mul_one_add {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma linear_height_growth_bound {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (submodule_independence : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have exh_100 : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have h_loc_23855 : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have h_loc_9973 : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast submodule_independence
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hne_106 : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left h_loc_23855 hlo_118) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_9973 (by linarith)

lemma quotient_size_mono_1 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : Quo_100 g W u)
    (hg : g ≤ g') : Quo_100 g' W u := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, analytic_polynomial_condition_of_special_linear, he⟩

lemma compatible_point_specialization {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K}
    {q : 𝓑.sta_100 → poi_100 F K} {M : Type} [DecidableEq M] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)} {z : FieldValuedPoint P.L F}
    {x : M → poi_100 F K} (hz : CompatiblePointEvaluation P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (eva_108 : value_1 (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = value_1 (x i) (𝓑.D f) / value_1 (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.partial_coordinate, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact eva_108)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [FieldValuedPoint.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have bounded_field_representation_one : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply eva_108; rw [← h1.2, h0]; simp only [FieldValuedPoint.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [FieldValuedPoint.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [FieldValuedPoint.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right bounded_field_representation_one, h1.2]

lemma variable_mem_singleton_adjoin {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : DerivationEmbeddingFamily D ι) (i : ι) (f : K) : P.x i f ∈ P.fg_adjoin_and_is_transcendence_basis {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end NumberFieldAbsoluteValue_4
end Corollaries_1.Curves_1
