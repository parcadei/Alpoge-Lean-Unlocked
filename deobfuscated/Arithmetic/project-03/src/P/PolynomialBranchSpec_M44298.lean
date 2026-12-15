module
public import P.ExistsNormalizedGenericPoint_M71067

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.IntegralFieldTower_1

open MvPolynomial w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.number_field_polynomial_2

section h_arg_1075

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def update_coordinate_vector (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem monomial_eq_normalized_prod (n : ι) (v : ι → K) (wed_100 : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ multiindex_size T m * m.prod (fun i e => update_coordinate_vector T n v i ^ e) := by
  unfold multiindex_size Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold update_coordinate_vector
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ wed_100)]
  · simp

theorem eval_scaled_polynomial (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (wed_100 : v n ≠ 0) (hD : ∀ m ∈ E.support, multiindex_size T m ≤ D) :
    eval₂ (Int.castRingHom K) v (polynomial_bound_succ_1 T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (update_coordinate_vector T n v) E := by
  unfold polynomial_bound_succ_1
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), monomial_eq_normalized_prod T n v wed_100 m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem successor_polynomial_evaluation (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (wed_100 : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (polynomial_condition_succ T n E) =
      v n ^ degree_in_variables T E * eval₂ (Int.castRingHom K) (update_coordinate_vector T n v) E :=
  eval_scaled_polynomial T n _ E v wed_100 fun _ hm => Finset.le_sup (f := multiindex_size T) hm

theorem exists_support_same_size (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (polynomial_bound_succ_1 T n D E).support) :
    ∃ m₀ ∈ E.support, multiindex_size T' m = multiindex_size T' m₀ := by
  classical
  unfold polynomial_bound_succ_1 at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold multiindex_size
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end h_arg_1075

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def rational_weight (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) : number_field_polynomial_2 𝒞 d₀ d' → ℚ := fun l =>
  if has_boolean_tag true l then ζ l / ζ (den true)
  else if has_boolean_tag false l then ζ l / ζ (den false)
  else if is_right_left_right l then ζ l / ζ auxiliary_number_field_polynomial else ζ l

private theorem rat_cast_eval_bivariate {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem boolean_denominator_identity (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) :
    update_coordinate_vector is_right_left_right auxiliary_number_field_polynomial (update_coordinate_vector (has_boolean_tag false) (den false)
      (update_coordinate_vector (has_boolean_tag true) (den true) fun l => (ζ l : ℚ))) = rational_weight ζ ∧
    update_coordinate_vector (has_boolean_tag true) (den true) (update_coordinate_vector (has_boolean_tag false) (den false)
      (update_coordinate_vector is_right_left_right auxiliary_number_field_polynomial fun l => (ζ l : ℚ))) = rational_weight ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [update_coordinate_vector, rational_weight, has_boolean_tag, is_right_left_right, den, auxiliary_number_field_polynomial]

theorem cast_eval_eq_scaled_eval (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ auxiliary_number_field_polynomial ≠ 0) (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (transform_polynomial E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (rational_weight ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : update_coordinate_vector (has_boolean_tag true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [update_coordinate_vector, has_boolean_tag, den]
  have e₃ : update_coordinate_vector (has_boolean_tag false) (den false)
      (update_coordinate_vector (has_boolean_tag true) (den true) fun l => (ζ l : ℚ)) auxiliary_number_field_polynomial = ζ auxiliary_number_field_polynomial := by
    simp [update_coordinate_vector, has_boolean_tag, auxiliary_number_field_polynomial]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have h_loc_7949 : ((ζ auxiliary_number_field_polynomial : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold transform_polynomial
  rw [rat_cast_eval_bivariate, successor_polynomial_evaluation _ _ _ _ ?h1, successor_polynomial_evaluation _ _ _ _ ?h2,
    successor_polynomial_evaluation _ _ _ _ ?h3, (boolean_denominator_identity ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ h_loc_7949)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact h_loc_7949

theorem denominator_clearing_degree_bound (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ auxiliary_number_field_polynomial ≠ 0) (E E' : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ((eval ζ (extension_compositum E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (degree_in_variables (has_boolean_tag true) E)
          (degree_in_variables (has_boolean_tag true) E') *
        (ζ (den false) : ℚ) ^ max (degree_in_variables (has_boolean_tag false) E)
          (degree_in_variables (has_boolean_tag false) E') *
        (ζ auxiliary_number_field_polynomial : ℚ) ^ max (degree_in_variables is_right_left_right E)
          (degree_in_variables is_right_left_right E') *
        eval₂ (Int.castRingHom ℚ) (rational_weight ζ) E := by
  have e₁ : ((ζ auxiliary_number_field_polynomial : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : update_coordinate_vector is_right_left_right auxiliary_number_field_polynomial (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [update_coordinate_vector, is_right_left_right, den]
  have e₃ : update_coordinate_vector (has_boolean_tag false) (den false)
      (update_coordinate_vector is_right_left_right auxiliary_number_field_polynomial fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [update_coordinate_vector, has_boolean_tag, is_right_left_right, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ is_right_left_right (den false : number_field_polynomial_2 𝒞 d₀ d') ∧
      ¬ is_right_left_right (den true : number_field_polynomial_2 𝒞 d₀ d') ∧
      ¬ has_boolean_tag false (den true : number_field_polynomial_2 𝒞 d₀ d') := by
    simp [is_right_left_right, has_boolean_tag, den]
  unfold extension_compositum
  rw [rat_cast_eval_bivariate, eval_scaled_polynomial _ _ _ _ _ ?v1 ?d1, eval_scaled_polynomial _ _ _ _ _ ?v2 ?d2,
    eval_scaled_polynomial _ _ _ _ _ ?v3 ?d3, (boolean_denominator_identity ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := multiindex_size _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := exists_support_same_size _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := multiindex_size _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := exists_support_same_size _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := exists_support_same_size _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := multiindex_size _) hm₀)

end Values

section Norms

open Polynomial

theorem map_truncated_coefficient_vector {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (truncated_coefficient_vector c d h i) = truncated_coefficient_vector (c.map f) d (h.map f) i := by
  simp only [truncated_coefficient_vector]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem map_weighted_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (weighted_coeff c d h) = weighted_coeff (c.map f) d (h.map f) := by
  simp only [weighted_coeff]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [polynomial_multiplication_matrix, map_truncated_coefficient_vector f hc]

theorem truncated_coeff_eq_zero_of_aeval_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : truncated_coefficient_vector (minpoly K θ) d h i = 0 := by
  simp only [truncated_coefficient_vector]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem power_basis_repr_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have exists_weighted_homogeneous_monic_relation : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' exists_weighted_homogeneous_monic_relation, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem weighted_coeff_eq_norm {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    weighted_coeff (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [weighted_coeff]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    power_basis_repr_aeval b hb]
  simp [polynomial_multiplication_matrix, truncated_coefficient_vector, mul_comm]

end Norms

section Homogeneous

theorem weighted_homogeneous_eval_smul {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
    (H : MvPolynomial σ ℤ) (hH : H.IsWeightedHomogeneous w m) :
    aeval (fun v => s ^ w v * z v) H = s ^ m * aeval z H := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hH (mem_support_iff.mp hd)
  have hp : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [hp, hw]
  ring

theorem vanishing_of_weighted_components {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [weighted_homogeneous_eval_smul w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def witt_tower_eval {𝒞 : Cone} {d₀ d' : ℕ} (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) : indexed_int_mv_polynomial 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (rational_weight ζ)

def witt_tower_specialization_hom {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (witt_tower_eval ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem tower_eval_eq_aeval (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) :
    witt_tower_specialization_hom ζ θ h = Polynomial.aeval θ (h.map (witt_tower_eval ζ)) := rfl

@[simp] theorem witt_tower_eval_constant (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ : L') (p : indexed_int_mv_polynomial 𝒞 d₀ d') :
    witt_tower_specialization_hom ζ θ (Polynomial.C p) = algebraMap ℚ L' (witt_tower_eval ζ p) := by
  simp [tower_eval_eq_aeval]

@[simp] theorem eval_indeterminate (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ : L') :
    witt_tower_specialization_hom ζ θ (Polynomial.X) = θ := by
  simp [tower_eval_eq_aeval]

@[simp] theorem witt_tower_eval_x (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (l : number_field_polynomial_2 𝒞 d₀ d') :
    witt_tower_eval ζ (X l) = rational_weight ζ l := by
  simp [witt_tower_eval]

theorem normalized_coordinate_eq_div (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) {c : Bool} {l : number_field_polynomial_2 𝒞 d₀ d'}
    (hl : has_boolean_tag c l) : rational_weight ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [has_boolean_tag] at hl
  subst hl
  cases c' <;> simp [rational_weight, has_boolean_tag, den]

theorem integral_coordinate_eq_div (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) {l : number_field_polynomial_2 𝒞 d₀ d'}
    (hl : is_right_left_right l) : rational_weight ζ l = ζ l / ζ auxiliary_number_field_polynomial := by
  rcases l with _ | (_ | _) | _ <;> simp [is_right_left_right] at hl
  simp [rational_weight, has_boolean_tag, is_right_left_right]

@[simp] theorem rational_assignment_den (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (c : Bool) :
    rational_weight ζ (den c) = ζ (den c) := by
  simp [rational_weight, has_boolean_tag, is_right_left_right, den]

theorem eval_of_integer_power_relation (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → indexed_int_mv_polynomial 𝒞 d₀ d') (hw : ∀ k, witt_tower_eval ζ (w k) = (N k : ℚ) / n)
    (hα : integer_power_relation θ n N α) : witt_tower_specialization_hom ζ θ (polynomial_of_vector_1 w) = α := by
  rw [hα, polynomial_of_vector_1]
  simp [map_sum, hw]

theorem witt_eval_rational_coordinates (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → indexed_int_mv_polynomial 𝒞 d₀ d')
    (hprim : witt_tower_specialization_hom ζ θ' (branch_polynomial_1 c) = algebraMap L L' θ)
    (hw : ∀ k, witt_tower_eval ζ (w k) = (N k : ℚ) / n) (hα : integer_power_relation θ n N α) :
    witt_tower_specialization_hom ζ θ' (extension_coordinate_polynomial c w) = algebraMap L L' α := by
  rw [hα, extension_coordinate_polynomial]
  simp [map_sum, hw, hprim]

theorem eval_comp_witt (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) :
    witt_tower_specialization_hom ζ θ (p.comp q) = Polynomial.aeval (witt_tower_specialization_hom ζ θ q) (p.map (witt_tower_eval ζ)) := by
  simp [tower_eval_eq_aeval, Polynomial.map_comp, Polynomial.aeval_comp]

theorem map_aeval_polynomial (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    witt_tower_specialization_hom ζ θ (aeval x G) = aeval (fun v => witt_tower_specialization_hom ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem map_branch_polynomial_eq_minpoly (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = rational_auxiliary_polynomial d' (ζ (den c)) (fun k => ζ (block_coordinate_poly c k))) :
    (branch_polynomial c).map (witt_tower_eval ζ) = minpoly ℚ θ := by
  rw [h, branch_polynomial, rational_auxiliary_polynomial]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, witt_tower_eval_x]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normalized_coordinate_eq_div ζ (c := c) (l := block_coordinate_poly c k) (by simp [has_boolean_tag, block_coordinate_poly])]

theorem map_auxiliary_polynomial_eq_minpoly [Algebra ℚ L] (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = rational_auxiliary_polynomial d₀ (ζ (den c)) (fun k => ζ (rational_basis_coordinate c k))) :
    (bool_indexed_auxiliary_polynomial c).map (witt_tower_eval ζ) = minpoly ℚ θ := by
  rw [h, bool_indexed_auxiliary_polynomial, rational_auxiliary_polynomial]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, witt_tower_eval_x]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normalized_coordinate_eq_div ζ (c := c) (l := rational_basis_coordinate c k) (by simp [has_boolean_tag, rational_basis_coordinate])]

theorem polynomial_branch_spec (c : Bool) : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [branch_polynomial]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end w_arith.AbelianHeights_1.IntegralFieldTower_1
