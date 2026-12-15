module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem weighted_homogeneous_congr_degree {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem weighted_homogeneous_of_zero {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem weighted_homogeneous_sum_2 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem weighted_homogeneous_sub_1 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem weighted_homogeneous_neg {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem weighted_homogeneous_const_mul_2 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem weighted_homogeneous_map_1 {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem weighted_homogeneous_pderiv_1 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem weighted_homogeneous_expand (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine weighted_homogeneous_sum_2 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem binary_weight_eq (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (w_arith.Roth_1.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w_arith.Roth_1.wt]

theorem weighted_homogeneous_transform (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (bivariate_transform p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    weighted_homogeneous_sub_1 (weighted_homogeneous_expand p h) (by simpa using h.pow p)
  unfold bivariate_transform
  exact weighted_homogeneous_sum_2 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def transformed_coefficient (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem affine_coeff_eq_zero {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : transformed_coefficient T u v Q j = 0 := by
  unfold transformed_coefficient
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem affine_expansion_sum {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (transformed_coefficient T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have h_mem_2404 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel h_mem_2404]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transformed_coefficient, map_sum, Finset.sum_mul]

def affine_coeff_linear_map (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := transformed_coefficient T u v Q j
  map_add' Q₁ Q₂ := by simp only [transformed_coefficient, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [transformed_coefficient, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section h_arg_8080
variable (p : ℕ) [Fact p.Prime]

theorem local_pair_pderiv_identity (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    polynomial_pair_relation p l m Ψ ^ p = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p +
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p := by
  have : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) t) : local_pair_relation p) ^ p = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [polynomial_pair_relation, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem residue_polynomial_expansion (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    residue_auxiliary_polynomial_1 p a b l m Ψ = Polynomial.C (polynomial_pair_relation p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Ψ) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Ψ)) := by
  rw [local_pair_pderiv_identity]
  simp only [residue_auxiliary_polynomial_1, auxiliary_coeff_poly, auxiliary_polynomial_coefficient, map_add, map_sub, map_mul]
  ring

theorem exists_weighted_degree_pair {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (h_mem_2233 : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (polynomial_pair_relation p l m Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) g ∧
      (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ)).IsWeightedHomogeneous
          (w_arith.Roth_1.wt a b) (p * g + p * (a + b)) := by
  have hP : (local_pair_of_polynomial p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ := weighted_homogeneous_map_1 _ hΦ
  have hX : (pderiv 0 (local_pair_of_polynomial p Φ)).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (δ - a) := by
    simpa [w_arith.Roth_1.wt] using weighted_homogeneous_pderiv_1 hP 0
  have hY : (pderiv 1 (local_pair_of_polynomial p Φ)).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (δ - b) := by
    simpa [w_arith.Roth_1.wt] using weighted_homogeneous_pderiv_1 hP 1
  have hc : (local_relation_of_bivariate p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (p * δ) :=
    weighted_homogeneous_map_1 _ (weighted_homogeneous_transform p hΦ)
  have hA : (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (p * b + p * δ) :=
    weighted_homogeneous_congr_degree
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 1).pow p)).mul hc)
      (by simp [w_arith.Roth_1.wt])
  have hB : (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (p * a + p * δ) :=
    weighted_homogeneous_congr_degree
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 0).pow p)).mul hc)
      (by simp [w_arith.Roth_1.wt])
  rcases h_mem_2233 with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [polynomial_pair_relation]
      exact (weighted_homogeneous_const_mul_2 hX _).add
        (weighted_homogeneous_const_mul_2 (weighted_homogeneous_congr_degree hY (by rw [hab])) _)
    · refine weighted_homogeneous_sub_1
        (weighted_homogeneous_const_mul_2 (weighted_homogeneous_congr_degree hA ?_) _)
        (weighted_homogeneous_const_mul_2 (weighted_homogeneous_congr_degree hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [polynomial_pair_relation]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact weighted_homogeneous_const_mul_2 hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact weighted_homogeneous_neg (weighted_homogeneous_const_mul_2
          (weighted_homogeneous_congr_degree hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [polynomial_pair_relation]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact weighted_homogeneous_const_mul_2 hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact weighted_homogeneous_const_mul_2 (weighted_homogeneous_congr_degree hA (by zify [ha]; ring)) _

theorem is_unit_of_weight_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : local_pair_relation p}
    (hh : h.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) 0) (eva_108 : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [binary_weight_eq] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => eva_108 (by rw [hC, h0, map_zero])).map C

def exists_polynomial_gl_curve_of_nilpotent (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem bounded_exponent_map_injective : Function.Injective exists_polynomial_gl_curve_of_nilpotent := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [exists_polynomial_gl_curve_of_nilpotent] at h0 h1
  exact Prod.ext h0 h1

def exists_independent_monomials (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev uniform_derivation_property (a b E T : ℕ) : Type := (j : Fin (T + 1)) → exists_independent_monomials p a b E j → preserves_product_and_polynomial p

def row_polynomial (a b E T : ℕ) (f : uniform_derivation_property p a b E T) (j : Fin (T + 1)) : local_pair_relation p :=
  ∑ q : exists_independent_monomials p a b E j, monomial (exists_polynomial_gl_curve_of_nilpotent q.1) (f j q)

def etale_chart_of_vector (a b E T : ℕ) : uniform_derivation_property p a b E T →ₗ[preserves_product_and_polynomial p] auxiliary_coefficient_polynomial p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (row_polynomial p a b E T f j)
  map_add' f g := by simp [row_polynomial, Finset.sum_add_distrib]
  map_smul' c f := by simp [row_polynomial, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem coeff_etale_chart {a b E T : ℕ} (f : uniform_derivation_property p a b E T) (j : Fin (T + 1)) :
    (etale_chart_of_vector p a b E T f).coeff j = row_polynomial p a b E T f j := by
  simp only [etale_chart_of_vector, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem coeff_etale_chart_eq_zero_of_lt {a b E T : ℕ} (f : uniform_derivation_property p a b E T) {j : ℕ} (hj : T < j) :
    (etale_chart_of_vector p a b E T f).coeff j = 0 := by
  simp only [etale_chart_of_vector, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem etale_chart_satisfies_constraint {a b E T : ℕ} (f : uniform_derivation_property p a b E T) : auxiliary_degree_condition p a b E (etale_chart_of_vector p a b E T f) := by
  intro j
  by_cases h_loc_10535 : j < T + 1
  · have hc : (etale_chart_of_vector p a b E T f).coeff j = row_polynomial p a b E T f ⟨j, h_loc_10535⟩ := coeff_etale_chart f ⟨j, h_loc_10535⟩
    rw [hc]
    constructor
    · refine weighted_homogeneous_sum_2 _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold exists_independent_monomials at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [binary_weight_eq, ← hq.2]
        simp [exists_polynomial_gl_curve_of_nilpotent, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold exists_independent_monomials at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [coeff_etale_chart_eq_zero_of_lt f (by omega)]
    exact ⟨weighted_homogeneous_of_zero rfl _, fun _ => rfl⟩

theorem etale_chart_nat_degree_le {a b E T : ℕ} (f : uniform_derivation_property p a b E T) : (etale_chart_of_vector p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => coeff_etale_chart_eq_zero_of_lt f (by exact_mod_cast hj)

theorem etale_chart_ne_zero {a b E T : ℕ} {f : uniform_derivation_property p a b E T} (hf : f ≠ 0) : etale_chart_of_vector p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : auxiliary_coefficient_polynomial p => (P.coeff j).coeff (exists_polynomial_gl_curve_of_nilpotent q.1)) h0
  simp only [coeff_etale_chart, Polynomial.coeff_zero, MvPolynomial.coeff_zero, row_polynomial, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (bounded_exponent_map_injective he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem twisted_derivation_expansion (a b E T : ℕ) : Module.finrank (preserves_product_and_polynomial p) (uniform_derivation_property p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then iterated_twisted_derivation a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (exists_independent_monomials p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold exists_independent_monomials iterated_twisted_derivation
  split_ifs <;> simp

theorem weighted_homogeneous_derivation {a b E T mem_weight_of_fixed_of_mem_weight j : ℕ} {u v : local_pair_relation p} {Q : auxiliary_coefficient_polynomial p} (hQ : auxiliary_degree_condition p a b E Q)
    (hu : u.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) mem_weight_of_fixed_of_mem_weight)
    (wed_100 : v.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (mem_weight_of_fixed_of_mem_weight + p * (a + b))) (hj : j ≤ T) :
    (transformed_coefficient T u v Q j).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (E + T * mem_weight_of_fixed_of_mem_weight - j * (mem_weight_of_fixed_of_mem_weight + p * (a + b))) := by
  unfold transformed_coefficient
  refine weighted_homogeneous_sum_2 _ _ fun i hi => ?_
  have h_mem_2404 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact weighted_homogeneous_of_zero (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact weighted_homogeneous_of_zero (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : local_pair_relation p).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) 0 := by
    rw [← map_natCast (C : preserves_product_and_polynomial p →+* local_pair_relation p)]
    exact isWeightedHomogeneous_C _ _
  refine weighted_homogeneous_congr_degree ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((weighted_homogeneous_neg wed_100).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * mem_weight_of_fixed_of_mem_weight ≤ T * mem_weight_of_fixed_of_mem_weight := Nat.mul_le_mul_right mem_weight_of_fixed_of_mem_weight hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (mem_weight_of_fixed_of_mem_weight + p * (a + b)) ≤ E + T * mem_weight_of_fixed_of_mem_weight := by nlinarith
  zify [hE, h_mem_2404, hji, h3]
  ring

end h_arg_8080

theorem exists_nonzero_kernel_of_finrank_lt {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem multivariate_bound_of_prime_polynomials (h_arg_4134 : multivariate_degree_condition_23) (h_arg_11179 : auxiliary_support_condition) (h_arg_12151 : auxiliary_transform_condition) : polynomial_dimension_condition_8 := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ eva_108 hrel h_mem_2233 h_loc_18314
  have hh : (local_pair_of_polynomial p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ := weighted_homogeneous_map_1 _ hΦ
  have hlt : Module.finrank (preserves_product_and_polynomial p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → preserves_product_and_polynomial p) <
      Module.finrank (preserves_product_and_polynomial p) (uniform_derivation_property p a b E T) := by
    rw [twisted_derivation_expansion, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact h_loc_18314
  by_cases hu : IsUnit (local_pair_of_polynomial p Φ)
  · obtain ⟨f, hf, -⟩ := exists_nonzero_kernel_of_finrank_lt
      (0 : uniform_derivation_property p a b E T →ₗ[preserves_product_and_polynomial p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → preserves_product_and_polynomial p)) hlt
    exact ⟨etale_chart_of_vector p a b E T f, etale_chart_ne_zero hf, etale_chart_satisfies_constraint f, etale_chart_nat_degree_le f,
      0, 0, 0, fun _ => 0, weighted_homogeneous_of_zero rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (is_unit_of_weight_zero p ha hb (h0 ▸ hh) eva_108)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have h_ne_zero_1125 : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have h_le_140 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, wed_100⟩ := exists_weighted_degree_pair p l m hΦ h_ne_zero_1125 h_le_140 h_mem_2233
  rw [residue_polynomial_expansion]
  have h_loc_1141 : (polynomial_pair_relation p l m Φ ^ p).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (p * g) := by
    simpa using hg.pow p
  have h_loc_22248 : IsRelPrime (polynomial_pair_relation p l m Φ ^ p) (local_pair_of_polynomial p Φ) := hrel.pow_left
  generalize polynomial_pair_relation p l m Φ ^ p = u at h_loc_1141 h_loc_22248 ⊢
  generalize (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ) -
    C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ)) = v at wed_100 ⊢
  choose L hL using fun j : Fin (T + 1) => h_arg_4134 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (local_pair_of_polynomial p Φ) ha hb hab hdvd eva_108 hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((affine_coeff_linear_map T u v j).restrictScalars (preserves_product_and_polynomial p)).comp (etale_chart_of_vector p a b E T))
  obtain ⟨f, hf, hF⟩ := exists_nonzero_kernel_of_finrank_lt F hlt
  refine ⟨etale_chart_of_vector p a b E T f, etale_chart_ne_zero hf, etale_chart_satisfies_constraint f, etale_chart_nat_degree_le f,
    u ^ T, T * (p * g), T, fun j => transformed_coefficient T u v (etale_chart_of_vector p a b E T f) j,
    by simpa using h_loc_1141.pow T, h_loc_22248.pow_left, fun j => ?_,
    affine_expansion_sum u v (etale_chart_nat_degree_le f)⟩
  beta_reduce
  by_cases h_loc_10535 : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (weighted_homogeneous_derivation (etale_chart_satisfies_constraint f) h_loc_1141 wed_100 h_loc_10535) hz
    rw [← mul_tsub]
    exact this
  · rw [affine_coeff_eq_zero (by omega)]
    exact dvd_zero _

end w_arith.Roth_1.NaturalScalarFamilyCondition
