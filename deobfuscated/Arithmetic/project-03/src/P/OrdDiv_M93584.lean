module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.NumberFieldIdealNorm
open Finset Real NumberField IsDedekindDomain Module w_arith.V.EffectiveForm_1 Corollaries_1.SumProduct_1
open scoped Classical

noncomputable def weighted_finite_height {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (x - 1)), (Δ q : ℝ) / 3 * log_residue_norm q / finrank ℚ K

theorem exceptional_of_injective_extension {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : Exceptional_1 e (v ∘ ι)) : Exceptional_1 E v := by
  obtain ⟨H, h_ne_zero_173, ⟨exists_weighted_homogeneous_monic_relation, h_loc_16179⟩, exi_115⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply h_ne_zero_173
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (exists_weighted_homogeneous_monic_relation.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact h_loc_16179.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact exi_115

private theorem log_residue_norm_nonneg {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ log_residue_norm q :=
  Real.log_natCast_nonneg _

private theorem local_height_le_weighted_sum {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    weighted_finite_height S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * log_residue_norm q) / finrank ℚ K / 3 := by
  calc weighted_finite_height S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * log_residue_norm q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (log_residue_norm_nonneg q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem affine_height_nonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ affineHeight_1 x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem ord_div {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le q (x / y) = valuation_pow_degree_le_of_total_degree_le q x - valuation_pow_degree_le_of_total_degree_le q y := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem local_height_induction_bound {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (h_le_4107 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q s = 0 ∧ ∀ j, valuation_pow_degree_le_of_total_degree_le q (u j) = 0) → affineHeight_1 s ≤ T → (∀ j, affineHeight_1 (u j) ≤ T) →
      ¬ Exceptional_1 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le q (u j - 1)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (height_cons_one_le_sum : ∀ i, v i ≠ 0) (h_mem_1658 : ∀ i, ∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q (v i) = 0)
    (h_loc_16384 : ¬ Exceptional_1 E v) (bounded_field_representation_one : ∀ j : Fin k, v j.succ ≠ 1) (hs : affineHeight_1 (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => affineHeight_1 (v j.succ) ≤ T), weighted_finite_height S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => affineHeight_1 (v j.succ) ≤ T) with blo_104
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have h_le_4501 : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := h_le_4107 #J h_le_4501 (v 0) u (height_cons_one_le_sum 0) (fun i => ⟨height_cons_one_le_sum _, bounded_field_representation_one _⟩)
    (fun q hq => ⟨h_mem_1658 0 q hq, fun i => h_mem_1658 _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => h_loc_16384 (exceptional_of_injective_extension hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (log_residue_norm_nonneg q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (bounded_field_representation_one _)
  have h_loc_24669 : (Δ q : ℝ) ≤ 3 * (valuation_pow_degree_le_of_total_degree_le q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (log_residue_norm_nonneg q)
  exact le_max_of_le_right (by linarith)

private theorem local_height_uniform_bound {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (h_lt_505 : 0 ≤ ρ) (hρ : ∀ x, weighted_finite_height S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (h_le_4107 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q s = 0 ∧ ∀ j, valuation_pow_degree_le_of_total_degree_le q (u j) = 0) → affineHeight_1 s ≤ T → (∀ j, affineHeight_1 (u j) ≤ T) →
      ¬ Exceptional_1 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le q (u j - 1)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (height_cons_one_le_sum : ∀ i, v i ≠ 0) (h_mem_1658 : ∀ i, ∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q (v i) = 0) :
    ∑ j : Fin k, weighted_finite_height S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if Exceptional_1 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight_1 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight_1 (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, affineHeight_1 (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (affine_height_nonneg_2 _) hT.le
  have mul_vec_mem_kernel : 0 ≤ (if Exceptional_1 E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have log_height_linear_family : 0 ≤ affineHeight_1 (v 0) / T := div_nonneg (affine_height_nonneg_2 _) hT.le
  have h_loc_15566 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_lt_505) (by norm_num)
  have h_le_5372 : 0 ≤ ρ / 3 := by linarith
  by_cases h_loc_9509 : Exceptional_1 E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < affineHeight_1 (v 0)
  · have szp_100 : ∑ j : Fin k, weighted_finite_height S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => weighted_finite_height S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if Exceptional_1 E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight_1 (v 0) / T := by
      rcases h_loc_9509 with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < affineHeight_1 (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h_loc_15566, mul_nonneg h_le_5372 hnn]
  · push Not at h_loc_9509
    obtain ⟨h_loc_16384, bounded_field_representation_one, hs⟩ := h_loc_9509
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => affineHeight_1 (v j.succ) ≤ T)]
    have h1 := local_height_induction_bound S Δ k E T B h_le_4107 v height_cons_one_le_sum h_mem_1658 h_loc_16384 bounded_field_representation_one hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ affineHeight_1 (v j.succ) ≤ T),
        weighted_finite_height S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, affineHeight_1 (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg h_le_5372 (div_nonneg (affine_height_nonneg_2 _) hT.le))
      have : 1 < affineHeight_1 (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc weighted_finite_height S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (affineHeight_1 (v j.succ) / T) := le_mul_of_one_le_right h_le_5372 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if Exceptional_1 E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight_1 (v 0) / T) :=
      mul_nonneg h_loc_15566 (by linarith)
    linarith

theorem prime_support_class_bound {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (h_mem_2483 : ∀ c ∈ Γ, ∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q c = valuation_pow_degree_le_of_total_degree_le q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * log_residue_norm q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (h_lt_654 : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional_1 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_le_4107 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q s = 0 ∧ ∀ j, valuation_pow_degree_le_of_total_degree_le q (u j) = 0) → affineHeight_1 s ≤ T → (∀ j, affineHeight_1 (u j) ≤ T) →
      ¬ Exceptional_1 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le q (u j - 1)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, weighted_finite_height S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, affineHeight_1 (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have h_ne_zero_207 : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have h_loc_23755 : #Q = #Γ := Finset.card_image_of_injOn hinj
  have h_loc_17890 : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have h_ne_zero_368 : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (h_ne_zero_207 c hc) hc0
  have h_lt_508 : ∀ x ∈ Q, ∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [ord_div q (h_ne_zero_207 c hc) hc0, h_mem_2483 c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with h_loc_22791
  have hN : 1 ≤ N := hR₀.trans hR
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_loc_24301 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_le_4450 : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [h_loc_23755]
  have h_lt_505 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (log_residue_norm_nonneg q))
      (Nat.cast_nonneg _)
  have h_le_5372 : ∀ x, weighted_finite_height S Δ x ≤ ρ / 3 := fun x => hρ ▸ local_height_le_weighted_sum S Δ x
  have h_loc_1826 : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, h_loc_23755, h_loc_17890, nsmul_eq_mul]
    simp
  have h_loc_16384 : (#(P.filter fun u => Exceptional_1 E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := h_lt_654 (fun _ => Q) N hN (fun _ => h_loc_23755.ge)
    rw [← hP, h_le_4450, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this h_le_1119
  have bounded_field_representation_one : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have exists_ad_nilpotent_eigenvector_of_row_pairings := Finset.sum_le_sum fun v (wed_100 : v ∈ P) =>
    local_height_uniform_bound S Δ k E ρ T B h_lt_505 h_le_5372 hT hB h_le_4107 v
      (fun i => h_ne_zero_368 _ (Fintype.mem_piFinset.1 wed_100 i)) (fun i => h_lt_508 _ (Fintype.mem_piFinset.1 wed_100 i))
  set G := ∑ c ∈ Γ, weighted_finite_height S Δ (c / c₀) with hG
  set finite_place_sum := ∑ c ∈ Γ, affineHeight_1 (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, weighted_finite_height S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [h_loc_1826, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if Exceptional_1 E v then (1 : ℝ) else 0) = #(P.filter fun u => Exceptional_1 E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h_loc_1826 (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have spe_100 : ∑ v ∈ P, affineHeight_1 (v 0) = (N : ℝ) ^ k * finite_place_sum := h_loc_1826 affineHeight_1 0
  have finite_prime_condition_of_max_valuation_diff : ∑ v ∈ P, ∑ j : Fin k, affineHeight_1 (v j.succ) / T = k * ((N : ℝ) ^ k * finite_place_sum) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h_loc_1826 (fun x => affineHeight_1 x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if Exceptional_1 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight_1 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight_1 (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if Exceptional_1 E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, affineHeight_1 (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, affineHeight_1 (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, h_le_4450] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_lt_505) (by norm_num)
  have h_loc_15795 : 0 < (N : ℝ) ^ k := pow_pos h_le_1119 k
  have h_le_4160 : 0 ≤ finite_place_sum := Finset.sum_nonneg fun c _ => affine_height_nonneg_2 _
  have hm1 := mul_le_mul_of_nonneg_left h_loc_16384 ha
  have par_101 := mul_le_mul_of_nonneg_left bounded_field_representation_one (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) h_loc_15795.le))
  have rational_function_derivation_identity : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * finite_place_sum) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * finite_place_sum / T) + ρ / 3 * (k * ((N : ℝ) ^ k * finite_place_sum) / T) =
        2 * k * ρ / (3 * T) * finite_place_sum * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, par_101, hT', hB']
  have rat_func_derivation_identity := le_of_mul_le_mul_right rational_function_derivation_identity h_loc_15795
  have h_loc_18474 : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) h_loc_24301 (by exact_mod_cast hR)) ha
  have height_ratio_le : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (finite_place_sum / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (finite_place_sum / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * finite_place_sum - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) h_le_1119.le
  linarith

theorem nonzero_class_family_estimate {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (eva_108 : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * log_residue_norm q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, weighted_finite_height S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * log_residue_norm q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_loc_18314 : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, weighted_finite_height S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * log_residue_norm q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (eva_108 Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => weighted_finite_height S Δ (c / c₀))]
    simp only [weighted_finite_height, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * log_residue_norm q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * log_residue_norm q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * log_residue_norm q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, weighted_finite_height S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [h_loc_18314 Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end Corollaries_1.SumProduct_1.NumberFieldIdealNorm
