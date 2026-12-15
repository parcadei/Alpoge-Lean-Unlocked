import P.TrivialPolynomialReduction_M00775
import P.DisjointAverageNormDistBounds_M58801
import P.AevalMapSubring_M19582
import P.WeightSingle_M29515
import P.CoordinateFrobeniusPow_M82888

section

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
    refine ⟨hτ, Submodule.fg_span ((finite_bounded_adjoint_span (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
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
    dif_105 (RelationTerm (exponent_vector r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (polynomial_threshold_ideal p (c + δ) Q) hfd hlt blo_104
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
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => h_mem_1180 ▸ (le_of_lt hβ : weight wr β ≤ T)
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
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hlo_118, by rwa [hrange] at hRS,
      h_loc_20370, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_loc_17074 a ha
  rw [cast_weight_eq_pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_loc_6758
  calc (p : ℝ) ^ m * finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left h_loc_3471 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (Pol_101 K (exponent_vector r n))}

private theorem weighted_ideal_add {θ : ℝ} {A B : Pol_101 K (exponent_vector r n)} (hA : weighted_ideal_condition p q θ A)
    (hB : weighted_ideal_condition p q θ B) :
    weighted_ideal_condition p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem weighted_ideal_mul_2 {s t : ℝ} {A B : Pol_101 K (exponent_vector r n)} (hA : weighted_ideal_condition p q s A)
    (hB : weighted_ideal_condition p q t B) :
    weighted_ideal_condition p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [derivative_mul_antidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 x.1 + finrank_adjoin_le_card_of_galois_labels p 1 x.2 = finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, support_partial_degree_add]
  by_cases h₁ : finrank_adjoin_le_card_of_galois_labels p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem polynomial_relation_condition_holds_14 : weighted_ideal_of_threshold_power := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ polynomial_threshold_ideal p c Q, weighted_ideal_condition p q δ A := fun A hA I hI =>
    hq (MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono (by linarith) Q (MultivariatePolynomialCoefficients.mem_threshold_ideal_add_weight hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : weighted_ideal_condition p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          weighted_ideal_mul_2 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => weighted_ideal_add hx hy
    convert h using 2
    push_cast
    ring

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

variable {σ A : Type} [CommRing A]

private theorem coeff_mul_weighted_components (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun binary_component hxy => ?_
  have hsum : weight w binary_component.1 + weight w binary_component.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff binary_component.1 = 0
  · simp [hx]
  by_cases hy : G.coeff binary_component.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w binary_component.1 = m by linarith, show weight w binary_component.2 = n by linarith]

private theorem weighted_norm_unit_bound [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, stable_subspace_of_commuting_span⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, h_arg_5452⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_mul_weighted_components w F G _ _ stable_subspace_of_commuting_span h_arg_5452 c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (stable_subspace_of_commuting_span a ha) (h_arg_5452 b hb)

private theorem weight_neg (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem polynomial_degree_condition_holds_3 : mul_support_weight_bracketing := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨weighted_norm_unit_bound w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := weighted_norm_unit_bound (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [weight_neg] at hle
  linarith

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def residue_polynomial_ideal (q : Ideal (Pol_101 K (exponent_vector r n))) :
    Pol_101 K (exponent_vector r n) →+* MvPolynomial (RelationTerm (exponent_vector r n)) (Pol_101 K (exponent_vector r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (eventually_distance_bound_of_rationality p (exponent_vector r n) K).toRingHom

private theorem mem_support_iff_derivative_not_mem (q : Ideal (Pol_101 K (exponent_vector r n))) (F : Pol_101 K (exponent_vector r n))
    (I : Mat_100 (exponent_vector r n)) :
    I ∈ (residue_polynomial_ideal p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def weighted_atlas_condition (q : Ideal (Pol_101 K (exponent_vector r n))) (F : Pol_101 K (exponent_vector r n)) : Prop :=
  ∃ I ∈ (residue_polynomial_ideal p K q F).support, ∃ a ∈ F.support, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ finrank_adjoin_le_card_of_galois_labels p 1 a / p

theorem polynomial_reduction_condition_holds : polynomial_dependence_of_degree_condition := by
  intro ext p _ K _ r n q R θ hq hR exists_weighted_homogeneous_monic_relation hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : RelationTerm (exponent_vector r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * exists_monic_division_degree_bound p v
  have hw : ∀ a : Mat_100 (exponent_vector r n), finrank_adjoin_le_card_of_galois_labels p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : Pol_101 K (exponent_vector r n), x ≠ 0 → x ∣ R → weighted_atlas_condition p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h_le_745 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_support_iff_derivative_not_mem q _ 0).2 ?_, 0, ?_, by simp [finrank_adjoin_le_card_of_galois_labels]⟩
      · have hcop : eventually_distance_bound_of_rationality p (exponent_vector r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (eventually_distance_bound_of_rationality p (exponent_vector r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih period_pairing_add_left_1 height_ratio_le
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans height_ratio_le)
      obtain ⟨a₁, ha₁, h_loc_9509⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans height_ratio_le)
      unfold weighted_ideal_condition at h_loc_9509
      push Not at h_loc_9509
      obtain ⟨I₁, hle₁, hI₁⟩ := h_loc_9509
      rw [← mem_support_iff_derivative_not_mem] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_le_6684⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 exists_weighted_homogeneous_monic_relation) ha
  have hθ : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ := by
    calc finrank_adjoin_le_card_of_galois_labels p 1 I ≤ finrank_adjoin_le_card_of_galois_labels p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_support_iff_derivative_not_mem q R I).1 hI (hind I hθ)

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem exists_prime_root_of_support_divisible {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem polynomial_evaluation_condition_holds_4 : polynomial_evaluation_condition_2 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : RelationTerm (exponent_vector r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < exponent_vector r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : RelationTerm (exponent_vector r n)) 1) F = 0 := h _ rfl
    rw [← MultivariatePolynomialCoefficients.coordinate_frobenius_pow l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    MultivariatePolynomialCoefficients.dvd_exponent_of_pderiv_eq_zero (partial_derivative_eq_zero_of_label (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := exists_prime_root_of_support_divisible F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end w_arith.MultivariatePolynomialCoefficients

end

end
