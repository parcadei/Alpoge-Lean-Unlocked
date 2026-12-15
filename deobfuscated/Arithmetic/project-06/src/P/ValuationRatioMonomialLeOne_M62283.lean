import P.SiegelGeneratorOfLift_M96865
import P.ExistsSeparatingVectorOverBase_M42386
import P.CardSupportLeOfHomogeneous_M44835

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1
open Fintype (card)

private theorem exists_option_indexing_preserving_sum {κ : Type} (T : Finset κ) {N : ℕ} (hT : T.card ≤ N) :
    ∃ p : Fin N → Option κ, ∀ {M : Type} [AddCommMonoid M] (h : κ → M), ∑ j, (p j).elim 0 h = ∑ α ∈ T, h α := by
  classical
  obtain ⟨emb⟩ : Nonempty (T ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hT)
  let p : Fin N → Option κ := fun j => if h : ∃ a, emb a = j then some (Classical.choose h).1 else none
  have hp : ∀ a : T, p (emb a) = some a.1 := by
    intro a
    have h : ∃ a', emb a' = emb a := ⟨a, rfl⟩
    simp only [p, h, dite_true]
    rw [emb.injective (Classical.choose_spec h)]
  refine ⟨p, fun h => ?_⟩
  rw [← Finset.sum_coe_sort T]
  have h1 : ∑ a : T, h a.1 = ∑ j ∈ Finset.univ.map emb, (p j).elim 0 h := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => by rw [hp]; rfl
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  have : ¬ ∃ a, emb a = j := fun ⟨a, ha⟩ => hj (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)
  simp only [p, this, dite_false]
  rfl

private theorem valuation_ratio_monomial_le_one {F W ι : Type} [Field F] [Fintype ι] [FunLike W F ℝ]
    [MonoidWithZeroHomClass W F ℝ] [NonnegHomClass W F ℝ] (w : W) (m : ι → F) (i₀ : ι)
    (hle : ∀ i, w (m i) ≤ w (m i₀)) (α : ι →₀ ℕ) : w (∏ i, (m i / m i₀) ^ α i) ≤ 1 := by
  rw [map_prod]
  refine Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow, map_div₀]
  exact pow_le_one₀ (div_nonneg (apply_nonneg w _) (apply_nonneg w _))
    (div_le_one_of_le₀ (hle i) (apply_nonneg w _))

private theorem scaled_root_monic_relation {E : Type} [CommRing E] {n : ℕ} (a : Fin n → E) (x d : E)
    (h : x ^ n + ∑ k : Fin n, a k * x ^ (k : ℕ) = 0) :
    (d * x) ^ n + ∑ k : Fin n, d ^ (n - k : ℕ) * a k * (d * x) ^ (k : ℕ) = 0 := by
  have key : ∀ k : Fin n, d ^ (n - k : ℕ) * a k * (d * x) ^ (k : ℕ) = d ^ n * (a k * x ^ (k : ℕ)) := by
    intro k
    have hd : d ^ n = d ^ (n - k : ℕ) * d ^ (k : ℕ) := by rw [← pow_add, Nat.sub_add_cancel k.2.le]
    rw [hd]
    ring
  rw [mul_pow, Finset.sum_congr rfl fun k _ => key k, ← Finset.mul_sum, ← mul_add, h, mul_zero]

private theorem aeval_comp_eq_sum_support {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (q : MvPolynomial ι E) (r : ι → F) :
    aeval (algebraMap F E ∘ r) q = ∑ α ∈ q.support, q.coeff α * algebraMap F E (∏ i, r i ^ α i) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [map_prod, map_pow]

private theorem integral_scaled_power_of_embedding_bound {E : Type} [Field E] {B : ℝ} {d : E} (h_loc_2131 : IsIntegral ℤ d)
    (hd : ∀ τ : E →+* ℂ, ‖τ d‖ ≤ Real.exp B) {x : E}
    (hx : IsIntegral ℤ (d * x) ∧ ∀ τ : E →+* ℂ, ‖τ (d * x)‖ ≤ 2 * Real.exp B) (m : ℕ) :
    IsIntegral ℤ (d ^ (m + 1) * x) ∧ ∀ τ : E →+* ℂ, ‖τ (d ^ (m + 1) * x)‖ ≤ 2 * Real.exp ((m + 1 : ℕ) * B) := by
  have he : d ^ (m + 1) * x = d ^ m * (d * x) := by ring
  rw [he]
  refine ⟨(h_loc_2131.pow m).mul hx.1, fun τ => ?_⟩
  rw [map_mul, map_pow, norm_mul, norm_pow, Real.exp_nat_mul, pow_succ]
  calc ‖τ d‖ ^ m * ‖τ (d * x)‖ ≤ Real.exp B ^ m * (2 * Real.exp B) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd τ) m) (hx.2 τ) (norm_nonneg _) (by positivity)
    _ = 2 * (Real.exp B ^ m * Real.exp B) := by ring

theorem integral_extension_condition_59 : scaled_substitution_monic_relation := by
  intro F γ σ E _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B y z q t₀ h_loc_18741 D hW hN hz hq hD hy t ϑ hreg b I u hI hu l
  set even_coordinate_form := algebraMap F E
  set m := 𝒮.row_100 c t ϑ with hm
  set d : E := even_coordinate_form (D : F)
  have h_loc_17736 : 𝒮.Regular_1 (algebraMap E E ∘ (even_coordinate_form ∘ c)) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) :=
    CoprimePolynomialSums.regular_map 𝒮 even_coordinate_form hreg
  have hIE : 𝒮.row_100 (algebraMap E E ∘ (even_coordinate_form ∘ c)) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) I ≠ 0 := by
    change 𝒮.row_100 (even_coordinate_form ∘ c) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) I ≠ 0
    rw [CoprimePolynomialSums.map_derivation_coefficient_det]
    exact (map_ne_zero even_coordinate_form).2 hI
  have heq := (hW.2.2.2 E (even_coordinate_form ∘ t) (even_coordinate_form ϑ) h_loc_17736 b).2 I u hIE hu l
  have h_loc_12721 : (fun I' => 𝒮.row_100 (algebraMap E E ∘ (even_coordinate_form ∘ c)) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) I' /
      𝒮.row_100 (algebraMap E E ∘ (even_coordinate_form ∘ c)) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) I) = even_coordinate_form ∘ fun I' => m I' / m I := by
    funext I'
    change 𝒮.row_100 (even_coordinate_form ∘ c) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) I' / 𝒮.row_100 (even_coordinate_form ∘ c) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) I = _
    simp only [CoprimePolynomialSums.map_derivation_coefficient_det, Function.comp_apply, map_div₀, hm]
  set v := 𝒮.extended_substitution (even_coordinate_form ∘ c) (even_coordinate_form ∘ t) (even_coordinate_form ϑ) (Sum.elim (z b) u) l
  have heq' : v ^ n + ∑ k : Fin n, aeval (even_coordinate_form ∘ fun I' => m I' / m I) (q b I l k) * v ^ (k : ℕ) = 0 := by
    rw [← h_loc_12721]
    exact heq
  have hs := scaled_root_monic_relation _ v d heq'
  have hcard : ∀ k, (q b I l k).support.card ≤ N := fun k => by
    refine (NumberFieldRelations.card_support_le_of_homogeneous _ (hW.1 b I l k)).trans (le_trans ?_ hN)
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
    exact Nat.pow_le_pow_right n.succ_pos (Nat.le_succ _)
  choose p h_mem_1249 using fun k => exists_option_indexing_preserving_sum (q b I l k).support (hcard k)
  have h_loc_2131 : IsIntegral ℤ d := (RingOfIntegers.isIntegral_coe D).algebraMap
  have h_loc_15222 : ∀ τ : E →+* ℂ, ‖τ d‖ ≤ Real.exp B := fun τ => hD (τ.comp even_coordinate_form)
  refine ⟨fun k j => (p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α,
    fun k j => (p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i, fun k j => ?_, fun k j w hw => ?_,
    fun k j w hw => ?_, ?_⟩
  · show IsIntegral ℤ ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α) ∧
      ∀ τ : E →+* ℂ, ‖τ ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α)‖ ≤
        2 * Real.exp ((n - k : ℕ) * B)
    have house_zero_2 : IsIntegral ℤ (0 : E) ∧ ∀ τ : E →+* ℂ, ‖τ 0‖ ≤ 2 * Real.exp ((n - k : ℕ) * B) :=
      ⟨isIntegral_zero, fun τ => by rw [map_zero, norm_zero]; positivity⟩
    rcases p k j with _ | α
    · exact house_zero_2
    · rcases Set.mem_insert_iff.1 (hq b I l k α) with h0 | hmem
      · simpa only [Option.elim, h0, mul_zero] using house_zero_2
      · obtain ⟨m', hm'⟩ : ∃ m', n - (k : ℕ) = m' + 1 := ⟨n - k - 1, by omega⟩
        simp only [Option.elim]
        rw [hm']
        exact integral_scaled_power_of_embedding_bound h_loc_2131 h_loc_15222 (hy _ hmem) m'
  · show w ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) ≤ 1
    rcases p k j with _ | α
    · simp
    · exact valuation_ratio_monomial_le_one w m I hw α
  · show w ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) ≤ 1
    rcases p k j with _ | α
    · simp
    · exact valuation_ratio_monomial_le_one w m I hw α
  · refine Eq.trans ?_ hs
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h_loc_5629 : ∀ j, ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α) *
        even_coordinate_form ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) =
        (p k j).elim 0 fun α => d ^ (n - k : ℕ) * ((q b I l k).coeff α * even_coordinate_form (∏ i, (m i / m I) ^ α i)) :=
      fun j => by rcases p k j with _ | α <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => h_loc_5629 j, h_mem_1249, aeval_comp_eq_sum_support, Finset.mul_sum]

end w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
