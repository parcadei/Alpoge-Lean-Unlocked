import P.SmoothDiscriminantChart_M72512
import P.ExistsChartForParameterFiber_M12801

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

private def point_condition_map_coefficients {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_map_linear_1 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (point_condition_map_coefficients L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_eval_linear_map {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (point_condition_map_coefficients L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : point_condition_map_coefficients L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_map_linear_1, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : point_condition_map_coefficients L (f + g) = point_condition_map_coefficients L f + point_condition_map_coefficients L g := by
      ext b
      simp only [coeff_map_linear_1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_coordinate_base_change {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (Pol_101 R fun _ : ι => m + 1)) + exists_universal_support_polynomial p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (Pol_101 ℤ fun _ : ι => m + 1)) + exists_universal_support_polynomial p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [exists_universal_support_polynomial, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def integral_relation_polynomial {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : RelationTerm fun _ : ι => m + 1) : Pol_101 ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (Pol_101 ℤ fun _ : ι => m + 1)) + exists_universal_support_polynomial p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem aeval_support_polynomial_1 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : Pol_101 R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (Pol_101 R fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (integral_relation_polynomial p m a v)) G := by
  simp only [ev, witt_coordinate_base_change (R := R), WittVector.map_coeff]
  rfl

theorem prime_submodule_condition_holds : coeff_mem_of_weight_threshold := by
  intro h_exists_20 h_loc_9531 p _ m B d K A ι _ _ _ _ _ Z G hB hd hei_109 h_lt_654 γ
  by_contra hγ
  obtain ⟨L, hL, int_109⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_mem_505 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [int_109, Submodule.mem_bot] at this
  let f : Pol_101 K fun _ : ι => m + 1 := point_condition_map_coefficients L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_map_linear_1 L G
  have key := h_exists_20 h_loc_9531 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply hei_109
    intro h_le_6652
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_mem_505 _ h_le_6652])
  · intro a ha c hc
    apply h_lt_654 a ha c
    intro h_loc_5869
    rw [mem_support_iff, aeval_support_polynomial_1, coeff_eval_linear_map, ← aeval_support_polynomial_1] at hc
    exact hc (h_mem_505 _ h_loc_5869)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

private lemma coeff_pow_mem_witt_evaluation {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : Mat_100 fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      witt_evaluation_submodule p K (m + 1) x (finrank_adjoin_le_card_of_galois_labels p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma coeff_eq_sum_support {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : Pol_101 S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem prime_matrix_statement_holds : witt_column_eval_mem_product := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG exists_weighted_homogeneous_monic_relation
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [coeff_eq_sum_support]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [coeff_eq_sum_support, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have analytic_polynomial_condition_of_special_linear : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (coeff_pow_mem_witt_evaluation (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (coeff_pow_mem_witt_evaluation (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * finrank_adjoin_le_card_of_galois_labels p (1 : ι × κ → ℝ) b + c * finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := exists_weighted_homogeneous_monic_relation γ b analytic_polynomial_condition_of_special_linear
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

theorem polynomial_estimate_of_auxiliary_bounds : polynomial_elimination_condition_6 → polynomial_specialization_condition_10 → polynomial_degree_condition_15 →
    polynomial_reduction_property → multivariate_polynomial_condition_17 → witt_coeff_mem_submodule_product := by
  intro hC hL hO hR h_loc_5647 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_mem_816 hxv hu h_le_2504 hI hA
  by_cases exists_spanning_coordinates : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_ne_zero_368 := h_loc_5647 p m t k K S σ ν ρ Q x exists_spanning_coordinates h_mem_816 (IsUnit.of_mul_eq_one _ ha')
    subst h_ne_zero_368
    have h0 : map_of_equiv_add_smul p m x v (0 : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) = 0 := by simp [map_of_equiv_add_smul]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have h_le_4480 : t ≤ k := Nat.le_of_not_lt exists_spanning_coordinates
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk h_le_4480 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_le_2504 hI')
      (fun I' hI' hlo_166 => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_mem_816
        (fun l => (hxv l).1) hu hg hI' hlo_166) hI hA

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace polynomial_system_of_characteristic_phase

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem eval_add_sub_mem_ideal {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B)
    (a h : ι → B) (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

private theorem witt_eval_lift_1 {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (i : ν) :
    witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) (ρ i) = WittVector.map C (witt_vector_mv_polynomial_eval p K x (ρ i)) +
      eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S)
        (aeval g (witt_substitution_family p ρ x (.inr i))) := by
  set φ := eval₂Hom (WittVector.map (C : S →+* Pol_101 S fun _ : σ ⊕ ν => m + 1))
    (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) with hφ
  have key : ∀ P : MvPolynomial (σ ⊕ ν) (WittVector p K),
      witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) P = φ (aeval g (aeval (fun l => C (x l) + X l)
        (MvPolynomial.map (WittVector.map (algebraMap K S)) P))) := by
    intro P
    have h := congrArg (fun f => f P) (MvPolynomial.ringHom_ext
      (f := witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g))
      (g := φ.comp ((aeval g).toRingHom.comp ((aeval (fun l => C (x l) + X l)).toRingHom.comp
        (MvPolynomial.map (WittVector.map (algebraMap K S)))))) ?_ ?_)
    · exact h
    · intro a
      simp only [w_arith.exists_symplectic_action_with_shift.cartier_image_condition.witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        algebraMap_eq, hφ]
      refine WittVector.ext fun n => ?_
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    · intro l
      simp only [w_arith.exists_symplectic_action_with_shift.cartier_image_condition.witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        map_add, aeval_C, algebraMap_eq, hφ, lift_witt_polynomial_coordinates]
      rw [eval₂_add, eval₂_C]
  rw [key]
  simp only [witt_substitution_family, Sum.elim_inr, map_sub, aeval_C, algebraMap_eq, hφ, coe_eval₂Hom,
    eval₂_C]
  abel

private theorem coeff_eq_zero_of_truncation {ι R : Type} [CommSemiring R] (i : ι) (I : ι →₀ ℕ)
    (h : Finsupp.single i 1 ≠ I) : (X i : MvPolynomial ι R).coeff I = 0 := by
  classical
  rw [MvPolynomial.coeff_X']
  exact if_neg h

private theorem weight_single_one_1 {ι : Type} (ω : ι → ℤ) (s : ι) :
    Finsupp.weight ω (Finsupp.single s (1 : ℕ)) = ω s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

private def witt_vector_polynomial_atlas_condition (p m : ℕ) (Γ T : ℕ) {κ S : Type} [CommRing S]
    (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ truncation_ideal p m Γ T κ S

private theorem witt_eval_truncation_bound (hSub : CharacteristicPhaseAction) {Γ T : ℕ} {K S κ : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (hΓ : 2 * m + 2 ≤ Γ)
    (D : MvPolynomial κ (WittVector p S)) (hD : ∀ a ∈ D.support, T < a.degree) :
    witt_vector_polynomial_atlas_condition p m Γ T (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S) D) := by
  classical
  set Φ : ℤ → Submodule K S := fun n => if 0 ≤ n then ⊤ else ⊥ with hΦ
  set ω : (RelationTerm fun _ : κ => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2) with hω
  have hmono : Monotone Φ := by
    intro a b hab
    simp only [hΦ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  have h1 : (1 : S) ∈ Φ 0 := by simp [hΦ]
  have hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    simp only [hΦ]
    split_ifs with ha hb hab <;> simp_all <;> omega
  obtain ⟨log_height_add_le_of_finrank_le, height_bound_prod, -⟩ := hSub p m K S κ Φ ω hmono h1 hmul
  let coordinate_linear_map_2 : ℤ → WittVector p (Pol_101 S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  have hmem : ∀ {n : ℤ} {s : S}, 0 ≤ n → s ∈ Φ n := fun hn => by simp [hΦ, hn]
  have h_le_6728 : ∀ γ γ' a, γ' ≤ γ → coordinate_linear_map_2 γ a → coordinate_linear_map_2 γ' a := by
    intro γ γ' a h ha j hj I
    refine hmono ?_ (ha j hj I)
    have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left (show γ' - 2 * (j : ℤ) ≤ γ - 2 * j by linarith) hp
    linarith
  have hC : ∀ c : WittVector p S, coordinate_linear_map_2 0 (WittVector.map C c) := by
    intro c j hj I
    rw [WittVector.map_coeff, coeff_C]
    split_ifs with h
    · subst h
      apply hmem
      have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      rw [map_zero]
      nlinarith
    · exact Submodule.zero_mem _
  have hU : ∀ l, coordinate_linear_map_2 Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S l) := by
    intro l j hj I
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with hjm
    · by_cases h : Finsupp.single (⟨(l, j), hjm⟩ : RelationTerm fun _ : κ => m + 1) 1 = I
      · subst h
        apply hmem
        exact sub_nonneg.mpr (weight_single_one_1 ω _).ge
      · have h0 : (X (⟨(l, j), hjm⟩ : RelationTerm fun _ : κ => m + 1) : Pol_101 S fun _ : κ => m + 1).coeff
            I = 0 := by
          exact coeff_eq_zero_of_truncation _ _ h
        erw [h0]
        exact Submodule.zero_mem _
    · simp
  have ten_101 : ∀ γ a (n : ℕ), coordinate_linear_map_2 γ a → coordinate_linear_map_2 ((n : ℤ) * γ) (a ^ n) := by
    intro γ a n ha
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ]
      have e : ((n + 1 : ℕ) : ℤ) * γ = (n : ℤ) * γ + γ := by push_cast; ring
      rw [e]
      exact height_bound_prod _ _ _ _ ih ha
  have h_monic_17 : ∀ (a : κ →₀ ℕ) (s : WittVector p S), coordinate_linear_map_2 ((a.degree : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S) (monomial a s)) := by
    intro a s
    rw [coe_eval₂Hom, eval₂_monomial]
    have h_loc_23610 : ∀ t : Finset κ, coordinate_linear_map_2 (((∑ l ∈ t, a l : ℕ) : ℤ) * Γ)
        (∏ l ∈ t, exists_universal_support_polynomial p (fun _ : κ => m + 1) S l ^ a l) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hC 1
      | insert l t hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have e : (((a l + ∑ i ∈ t, a i : ℕ) : ℤ) * Γ) =
            (a l : ℤ) * Γ + ((∑ i ∈ t, a i : ℕ) : ℤ) * Γ := by push_cast; ring
        rw [e]
        exact height_bound_prod _ _ _ _ (ten_101 _ _ (a l) (hU l)) ih
    have := height_bound_prod _ _ _ _ (hC s) (h_loc_23610 a.support)
    rw [zero_add] at this
    exact this
  have szp_100 : coordinate_linear_map_2 (((T + 1 : ℕ) : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S) D) := by
    rw [D.as_sum, map_sum]
    refine Finset.sum_induction _ (coordinate_linear_map_2 (((T + 1 : ℕ) : ℤ) * Γ))
        (fun a b ha hb => (log_height_add_le_of_finrank_le _ _ _ ha hb).1)
      ?_ ?_
    · intro j hj I
      simp
    · intro a ha
      refine h_le_6728 _ _ _ ?_ (h_monic_17 a _)
      have := hD a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  intro j hj I hI
  have h_loc_17787 := szp_100 j hj I
  have eva_108 := mem_support_iff.mp hI
  have hnn : 0 ≤ Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j) := by
    by_contra hneg
    have hbot : Φ (Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j)) = ⊥ := by
      simp only [hΦ, hneg, ite_false]
    rw [hbot, Submodule.mem_bot] at h_loc_17787
    exact eva_108 h_loc_17787
  have hidx : ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight ω I := by
    simp only [index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, hω]
    refine Finset.sum_congr rfl fun v _ => ?_
    have wed_100 : v.1.2 < m + 1 := v.2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_loc_25132 : (2 * m + 2 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have adj_101 : (0 : ℤ) ≤ T := by positivity
  have hX : (T : ℤ) + 1 ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j := by push_cast; nlinarith
  have hpX := mul_le_mul_of_nonneg_right hpj
      (show (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j by linarith)
  have : (T : ℤ) < index p m Γ I := by rw [hidx]; linarith
  exact_mod_cast this

private theorem coeff_add_sub_mem_truncation_ideal {Γ T : ℕ} {κ S : Type} [CommRing S]
    (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)) (hb : witt_vector_polynomial_atlas_condition p m Γ T b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j ∈ truncation_ideal p m Γ T κ S := by
  set b' : WittVector p (Pol_101 S fun _ : κ => m + 1) :=
    WittVector.mk p fun i => if i ≤ m then b.coeff i else 0 with hb'
  have trace_bound_of_entry_bounds : (a + b).coeff j = (a + b').coeff j := by
    have h1 : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) b' := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hb', WittVector.coeff_mk]
      simp [show (i : ℕ) ≤ m by omega]
    have h2 : WittVector.truncate (j + 1) (a + b) = WittVector.truncate (j + 1) (a + b') := by
      rw [map_add, map_add, h1]
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h2
    simpa only [WittVector.coeff_truncate] using this
  have h0 : a.coeff j = (a + 0).coeff j := by rw [add_zero]
  rw [trace_bound_of_entry_bounds, h0, WittVector.add_coeff, WittVector.add_coeff]
  have hf : Function.uncurry ![a.coeff, b'.coeff] =
      Function.uncurry ![a.coeff, (0 : WittVector p (Pol_101 S fun _ : κ => m + 1)).coeff] +
        fun q : Fin 2 × ℕ => if q.1 = 1 then b'.coeff q.2 else 0 := by
    funext ⟨k, i⟩
    fin_cases k <;> simp
  simp only [WittVector.peval, aeval_def]
  rw [hf]
  refine eval_add_sub_mem_ideal _ _ _ _ (fun q => ?_) _
  split_ifs
  · simp only [hb', WittVector.coeff_mk]
    split_ifs with h
    · exact hb _ h
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
private theorem eval_of_coeff_congr {Γ T : ℕ} {K S κ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (a b : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i, ∀ j ≤ m, (a i).coeff j - (b i).coeff j ∈ truncation_ideal p m Γ T κ S)
    (M : AnalyticCoordinateData K (m + 1) ν) :
    ev K _ a M - ev K _ b M ∈ truncation_ideal p m Γ T κ S := by
  have hab : (fun v : RelationTerm fun _ : ν => m + 1 => (a v.1.1).coeff v.1.2) =
      (fun v => (b v.1.1).coeff v.1.2) + fun v =>
          (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2 := by
    funext v; simp
  have key := eval_add_sub_mem_ideal (algebraMap K (Pol_101 S fun _ : κ => m + 1))
    (fun v : RelationTerm fun _ : ν => m + 1 => (b v.1.1).coeff v.1.2)
    (fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2) (truncation_ideal p m Γ T κ S)
    (fun v => h _ _ (Nat.lt_succ_iff.mp v.2)) M
  rw [← hab] at key
  simpa only [ev, aeval_def] using key

end polynomial_system_of_characteristic_phase

open polynomial_system_of_characteristic_phase in
theorem polynomial_factorization_spec : polynomial_system_of_characteristic_phase := by
  intro hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w M hΓ hg
  refine eval_of_coeff_congr _ _ (fun i j hj => ?_) M
  obtain ⟨-, -, hgi, -⟩ := hg (Sum.inr i)
  have hD := witt_eval_truncation_bound (p := p) (K := K) (m := m) (Γ := Γ) (T := T) (κ := σ ⊕ ν) (S := S)
    hSub hΓ _ hgi
  have he : witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) (ρ i) =
      (WittVector.map C (witt_vector_mv_polynomial_eval p K x (ρ i)) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) +
        eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S)
          (aeval g (witt_substitution_family p ρ x (.inr i)) - X (.inr i)) := by
    rw [witt_eval_lift_1, map_sub]
    simp only [coe_eval₂Hom, eval₂_X]
    ring
  rw [he]
  exact coeff_add_sub_mem_truncation_ideal _ _ hD hj

end w_arith.FixedDegree_1

end
