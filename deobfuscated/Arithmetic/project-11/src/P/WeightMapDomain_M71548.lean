import P.TrivialPolynomialReduction_M00775
import P.DisjointAverageNormDistBounds_M58801
import P.AevalMapSubring_M19582
import P.WeightSingle_M29515

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem cast_finsupp_weight {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem weight_map_domain_2 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem cast_weight_eq_pow_mul {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : Mat_100 (exponent_vector r (m + 1))) :
    ((weight (fun v : RelationTerm (exponent_vector r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * finrank_adjoin_le_card_of_galois_labels p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, support_partial_degree_add, mul_add]
  | single v k =>
    have wed_100 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, MultivariatePolynomialCoefficients.weight_single_1, exists_monic_division_degree_bound, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at wed_100 ⊢
    rw [← Nat.add_sub_cancel' wed_100, pow_add]
    field_simp

theorem polynomial_degree_condition_verified : ratio_multiplier_criterion := by
  intro dif_105 hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ h_le_5759 he h_loc_14297
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have projection_intertwines_matrix : 0 < p ^ m := pow_pos hp0 m
  have h_loc_6758 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast projection_intertwines_matrix
  set w : RelationTerm (exponent_vector r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ RelationTerm (exponent_vector r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (Pol_101 K (exponent_vector r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : Mat_100 (exponent_vector r (m + 1)) | finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c})
  have h_mem_636 : ∀ Q' ∈ U, Q' ∈ polynomial_threshold_ideal p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (polynomial_threshold_ideal p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact MultivariatePolynomialCoefficients.derivation_of_witt_relations hI Q) hQ'
  have h_mem_969 : ∀ Q' ∈ U, Q' ∈ weight_filtration_1 p (exponent_vector r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weight_filtration_1 p (exponent_vector r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ - finrank_adjoin_le_card_of_galois_labels p 1 I := derivative_mem_weight_filtration_2 I hQ ha
      show finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ
      linarith [MultivariatePolynomialCoefficients.unit_weight_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : WeightedShiftHypotheses w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((finite_bounded_adjoint_span (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ := h_mem_969 Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [cast_weight_eq_pow_mul, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h_loc_6758.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) projection_intertwines_matrix
    · have wed_100 : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel wed_100]
    · obtain ⟨R, hR, hlo_118, hRS⟩ := h_loc_14297
      refine ⟨R, ?_, hlo_118, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h_le_5759) projection_intertwines_matrix
  have blo_104 : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ polynomial_threshold_ideal p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono ?_ Q (derivative_mem_threshold_ideal (h_mem_636 Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_map_domain_2 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, cast_weight_eq_pow_mul, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h_loc_6758]
  obtain ⟨R, hlo_118, hRS, h_loc_20370, h_loc_17074⟩ :=
    dif_105 (RelationTerm (exponent_vector r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (polynomial_threshold_ideal p (c + δ) Q) hfd hlt blo_104
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h_loc_10126 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with h_arg_14208
  have hT : 0 < T := by
    rw [h_arg_14208]
    exact_mod_cast Nat.mul_pos hδ projection_intertwines_matrix
  have h_mem_1180 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, h_arg_14208, hwr, ← cast_finsupp_weight, Nat.cast_le]
  have hfin : A.Finite := h_mem_1180 ▸ finite_weight_le h_loc_10126 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => h_mem_1180 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h_loc_18314 := special_linear_count_lower_bound h_loc_10126 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h_loc_10126 v
  have height_bound_scaled_monomial : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have has_independent_restrictions : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [h_arg_14208]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h_loc_18314
    exact h_loc_18314.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have h_loc_3471 : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [height_bound_scaled_monomial]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) has_independent_restrictions k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hlo_118, by rwa [hrange] at hRS, h_loc_20370, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_loc_17074 a ha
  rw [cast_weight_eq_pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_loc_6758
  calc (p : ℝ) ^ m * finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left h_loc_3471 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end w_arith.MultivariatePolynomialCoefficients
