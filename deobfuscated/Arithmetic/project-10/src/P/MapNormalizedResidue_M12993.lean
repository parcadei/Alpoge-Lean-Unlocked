module
public import P.ExistsInvariantLeftIdentity_M93393
public import Q.ArithmeticAction_M54411

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem map_normalized_residue (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (normalized_residue_map c x F) = normalized_residue_map c (fun v => φ (x v)) F := by
  simp only [normalized_residue_map, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem map_residue_weighted_subobject (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (residue_weighted_subobject c x Θ a) = residue_weighted_subobject c (fun v => φ (x v)) (φ Θ) a := by
  simp only [residue_weighted_subobject]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => map_normalized_residue φ c x F

variable {s : ℕ} {ν : Type}

theorem normalized_residue_rename_inl (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    normalized_residue_map c x (rename (Sum.map id Sum.inl) F) = normalized_residue_map c (fun i => x (.inl i)) F := by
  simp only [normalized_residue_map, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem map_rename_sum_variables (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    residue_weighted_subobject c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = residue_weighted_subobject c (fun i => x (.inl i)) Θ a := by
  simp only [residue_weighted_subobject, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => normalized_residue_rename_inl c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem constant_coeff_normalized_residue (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (normalized_residue_map c x F).coeff 0 = normalized_residue_map c (fun v => (x v).coeff 0) F :=
  map_normalized_residue WittVector.constantCoeff c x F

theorem weighted_residue_coeff_zero (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (residue_weighted_subobject c x Θ a).coeff 0 = residue_weighted_subobject c (fun v => (x v).coeff 0) (Θ.coeff 0) a :=
  map_residue_weighted_subobject WittVector.constantCoeff c x Θ a

theorem coeff_truncate_out {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem truncate_eq_of_congruent {n : ℕ} {a b : WittVector p S} (h : MonicPlaneModel n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem truncated_mul_coeff_zero {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem truncate_coeff_zero_1 {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem is_unit_truncate_of_coeff_zero {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact MultivariatePolynomial_2.truncate_prime_power_eq_one h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem ev_eq_of_coeff_eq {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : WittCoordinateLift p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : Pol_101 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end exists_surjective_witt_lift

section exists_homogeneous_substitution
variable {Φ : Type} {s m : ℕ}

def sum_indexed_relation_term : Φ ⊕ polynomial_index_family_2 s m → RelationTerm fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def extended_relation_term : RelationTerm fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem relation_index_parameter (a : Φ) : (sum_indexed_relation_term (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem relation_index_coordinate (v : Option (Fin s) × Fin (m + 1)) :
    (sum_indexed_relation_term (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem relation_index_fin (i : Fin s) :
    (sum_indexed_relation_term (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def auxiliary_atlas_polynomial (D : ℕ) (R : MvPolynomial (Φ ⊕ polynomial_index_family_2 s m) K) :
    Pol_101 K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single extended_relation_term (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) b) +
    Finsupp.mapDomain sum_indexed_relation_term b) (R.coeff b)

theorem prod_smul_eq_pow_weight {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : polynomial_index_family_2 s m → A)
    (b : Φ ⊕ polynomial_index_family_2 s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem weighted_relation_eval_smul {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ polynomial_index_family_2 s m) K)
    (hR : MultivariatePolynomial_2.weighted_polynomial_relation_1 (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) D R)
    (g : RelationTerm (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : polynomial_index_family_2 s m → A)
    (hg : ∀ i, g (sum_indexed_relation_term i) = Sum.elim (fun a => g extended_relation_term * v a) L i) :
    aeval g (auxiliary_atlas_polynomial D R) = g extended_relation_term ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [auxiliary_atlas_polynomial, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g extended_relation_term ^ D = g extended_relation_term ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) b) *
      g extended_relation_term ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [prod_smul_eq_pow_weight, hD]
  ring

theorem division_degree_bound_eq_pow_ratio (p : ℕ) [Fact p.Prime] {ι : Type} (v : RelationTerm fun _ : ι => m + 1) :
    exists_monic_division_degree_bound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem relation_index_weight_le (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (harnack_imaginary_part : a ≤ 1)
    (h_loc_11953 : ∀ y, ω (.inl y) = a) (h_loc_13889 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ polynomial_index_family_2 s m) :
    ω (sum_indexed_relation_term i).1.1 * exists_monic_division_degree_bound p (sum_indexed_relation_term i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) i : ℝ) + (Sum.elim 0 (indexed_monomial_value p) i : ℕ)) / (p : ℝ) ^ m := by
  have projection_intertwines_matrix : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [division_degree_bound_eq_pow_ratio]
  rcases i with a' | v | i
  · rw [relation_index_parameter]
    simp [h_loc_11953, div_eq_mul_inv]
  · rw [relation_index_coordinate]
    simp only [Sum.elim_inr, Sum.elim_inl, indexed_monomial_value, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (h_loc_13889 _).2) projection_intertwines_matrix.le
  · rw [relation_index_fin]
    simp only [Sum.elim_inr, h_loc_11953, indexed_monomial_value, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right harnack_imaginary_part projection_intertwines_matrix.le

theorem indexed_monomial_weight_estimate (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ polynomial_index_family_2 s m) K)
    (hD : MultivariatePolynomial_2.weighted_polynomial_relation_1 (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) D R) (hκ : MultivariatePolynomial_2.weighted_polynomial_relation_1 (Sum.elim 0 (indexed_monomial_value p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (harnack_imaginary_part : a ≤ 1) (h_loc_11953 : ∀ y, ω (.inl y) = a)
    (h_loc_13889 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    auxiliary_atlas_polynomial D R ∈ weight_filtration_1 p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have projection_intertwines_matrix : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine mem_iff_support_weight_le.2 fun e he => ?_
  rw [auxiliary_atlas_polynomial, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have lie_bracket_eq_zero_of_ne := mem_support_iff.2 eva_108
  rw [Finset.mem_singleton.1 (support_monomial_subset lie_bracket_eq_zero_of_ne), support_partial_degree_add]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) b
  set weighted_norm_bound_descent := Finsupp.weight (Sum.elim 0 (indexed_monomial_value p) : Φ ⊕ polynomial_index_family_2 s m → ℕ) b
  have h_loc_6437 : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (extended_relation_term (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, division_degree_bound_eq_pow_ratio]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [h_loc_11953, nsmul_eq_mul, pow_zero]
    ring
  have is_unit_of_matrix_base_change : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain sum_indexed_relation_term b) ≤ (a * W₁ + weighted_norm_bound_descent) / (p : ℝ) ^ m := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * exists_monic_division_degree_bound p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + weighted_norm_bound_descent) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ polynomial_index_family_2 s m → ℕ) i : ℝ) + (Sum.elim 0 (indexed_monomial_value p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, weighted_norm_bound_descent, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (relation_index_weight_le p ω a harnack_imaginary_part h_loc_11953 h_loc_13889 i) (Nat.cast_nonneg _)
  rw [h_loc_6437]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (weighted_norm_bound_descent : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain sum_indexed_relation_term b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + weighted_norm_bound_descent) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + weighted_norm_bound_descent) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) projection_intertwines_matrix.le

end exists_homogeneous_substitution

section algebra
variable {R : Type} [CommRing R]

theorem residue_weighted_subobject_zero {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : residue_weighted_subobject c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem eq_of_unit_mul_eq {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem eq_mul_of_unit_relations {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem balance_unit_powers {D dl U t y Z z rational_matrix_algebra_extension_condition linear_independent_and_pow_smul_mem_span h_linIndep_70 h_arg_14361 : R} {a b f670928 en ε : ℕ} (hab : b + en = a + f670928 + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * h_linIndep_70)
    (hz : D * Z = z) (abv_100 : dl * U ^ f670928 * z = D * U ^ en * h_arg_14361) (h_ne_zero_631 : dl * rational_matrix_algebra_extension_condition = h_linIndep_70) (hGf : dl * linear_independent_and_pow_smul_mem_span = h_arg_14361)
    (hinv : linear_independent_and_pow_smul_mem_span * rational_matrix_algebra_extension_condition = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * rational_matrix_algebra_extension_condition :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * h_ne_zero_631)
  have e2 : U ^ f670928 * Z = U ^ en * linear_independent_and_pow_smul_mem_span :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ f670928 * hz + abv_100 - D * U ^ en * hGf)
  refine (hU.pow (a + f670928)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ f670928 * Z) * e1 + U ^ b * rational_matrix_algebra_extension_condition * e2 + U ^ b * U ^ en * hinv

theorem mul_pow_eq_pow_of_units {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem pow_mul_eq_of_unit_relations {D dl U Z z Ξ h_arg_5572 : R} {f670928 en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (abv_100 : dl * U ^ f670928 * z = D * U ^ en * Ξ) (hχ : dl * h_arg_5572 = Ξ) : h_arg_5572 * U ^ en = U ^ f670928 * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ f670928) * hz - abv_100 + D * U ^ en * hχ)

theorem eq_pow_mul_of_unit_pow {U h_loc_10924 β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (h_loc_3471 : U ^ (N * q) * h_loc_10924 = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : h_loc_10924 = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [h_loc_3471, pow_mul G, ← hβ]
  ring

end algebra

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
