module

public import P.Sized_M66245
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial

namespace absolute_value_condition_of_radial_contraction

section h_arg_6098

variable {σ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem bounded_of_variable_or_constant : Bounded_1 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_one]; rfl

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_monomial_le]; norm_num

theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (-P) ≤ 2 ^ g
  rw [w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_neg]; exact hP.2

theorem mv_polynomial_mul_bounded_add {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, Bounded_1 a (f i)) :
    Bounded_1 (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_of_variable_or_constant
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact mv_polynomial_mul_bounded_add (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem bounded_pow_1 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (k : ℕ) : Bounded_1 (k * a) (P ^ k) := by
  simpa using bounded_finset_prod (Finset.range k) (fun _ => P) fun _ _ => hP

theorem coeff_sum_monomials_2 {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem height_bound_of_coeff_bounds {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded_1 g (b k)) :
    height_polynomial_bound g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [coeff_sum_monomials_2]
  split_ifs
  · exact hb _
  · exact bounded_zero_1 g

theorem monic_relation_size_bound {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded_1 g (b k)) :
    height_polynomial_bound g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (height_bound_of_coeff_bounds b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_sum_monomials_2]
  split_ifs with h₁ h₂
  · omega
  · simpa using effective_form_bound_mono (Nat.zero_le g) bounded_of_variable_or_constant
  · simpa using bounded_neg (hb _)
  · simpa using bounded_zero_1 g

end h_arg_6098

section h_arg_12637

variable {G : ℕ → ℕ}

theorem lem_100 (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem iterate_le_size_add_mul (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact lem_100 hG _)

theorem iterate_mono_of_prime_power_window (hG : Num_100 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem mul_sq_mul_le_fourth_pow (hG : Num_100 G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem cubic_sum_le_next_iterate (hG : Num_100 G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (mul_sq_mul_le_fourth_pow hG _)

end h_arg_12637

section Algebra

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem algebraic_of_larger_coefficient_ring {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem algebraic_over_generators_and_basis (X : FieldWithFinitelyGeneratedSubfield) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact algebraic_of_larger_coefficient_ring _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem integral_relation_of_scaled_root {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem adjoin_scaled_singleton {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def eval_to_generated_ring : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem map_generated_polynomial_eval (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (eval_to_generated_ring c x P) = eval_nested_mv_polynomial c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem eval_nested_clear_denominators (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial c x P = aeval (Sum.elim c x) P := by
  rw [eval_nested_mv_polynomial, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem eval_rename_option (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c x t a = Polynomial.aeval t (a.map (eval_to_generated_ring c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (eval_to_generated_ring c x) = eval_nested_mv_polynomial c x from
      RingHom.ext (map_generated_polynomial_eval c x)]
  rfl

end Evaluation

section CommonModulusApproximation_1

variable {G : ℕ → ℕ}

theorem algebraic_size_pow (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {N : ℕ} {t : E.K} (ht : Alg_102 N E.y t) {k : ℕ}
    (hk : k ≤ N) : Alg_102 (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, effective_form_bound_mono (by simpa using hk) (bounded_pow_1 (degree_coeff_bound_variable ()) k),
      effective_form_bound_mono (Nat.zero_le N) bounded_of_variable_or_constant, by simp, by simp⟩

theorem alg_of_size_normalized_eval (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {N : ℕ} {ι : Type} (v : ι → E.K)
    (wed_100 : ∀ i, Alg_102 N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : Bounded_1 N P) :
    Alg_102 (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ wed_100 ⟨P, 1, hP, effective_form_bound_mono (Nat.zero_le N) bounded_of_variable_or_constant, by simp, by simp⟩

theorem invariant_family_algebraic_size (hG : Num_100 G) (hSp : Pol_100.Span G) (hQ : Pol_100.Quot G) (E : FinitelyIndexedField) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (wed_100 : E.Inv_100 N v) (hz : E.Inv_100 N z)
    (hx : Alg_102 N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, Bounded_1 (G (G N)) (p k) ∧
      Bounded_1 (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x wed_100 hz hx hmem
  have h := lem_100 hG N
  have hv' : E.Inv_100 (G N) v := ⟨wed_100.1.trans h, wed_100.2.1.trans h, fun l => alg_111 h (wed_100.2.2 l)⟩
  have hq : ∀ k, Quo_100 (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end CommonModulusApproximation_1

theorem eval_clear_denominators_1 {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem bounded_mul_prod_erase {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, Bounded_1 m (p k))
    (hq : ∀ k, Bounded_1 m (q k)) (k : Fin n) : Bounded_1 (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  effective_form_bound_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (mv_polynomial_mul_bounded_add (hp k) (bounded_finset_prod _ _ fun i _ => hq i))

theorem bounded_variant_polynomial {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, Bounded_1 m (q k)) :
    Bounded_1 (n * m) (∏ k, q k) := by
  simpa using bounded_finset_prod Finset.univ q fun k _ => hq k

end absolute_value_condition_of_radial_contraction

open absolute_value_condition_of_radial_contraction in
theorem archimedean_bound_holds : absolute_value_condition_of_radial_contraction := by
  intro G G' hL h_loc_2020 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨h_mem_1466, hR, -, -, hQ, hSp, -, -, -, -, -, h_le_7967⟩ := h_loc_2020
  classical
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_le_size_add_mul hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have h_loc_6340 : ∀ i, Alg_102 g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have h_loc_23896 : ∀ N, g ≤ N → E.Inv_100 N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => alg_111 h (h_loc_6340 i)⟩
  obtain ⟨h_loc_18741, -, h_le_7333, h_arg_3047, hd, h_loc_2355⟩ := h_le_7967 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (h_loc_23896 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => algebraic_over_generators_and_basis X c hS.base (w l)
  obtain ⟨d, h_arg_11332⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) h_loc_18741).natDegree = d := ⟨_, rfl⟩
  rw [h_arg_11332] at hd
  have exists_normalized_moment_derivative : d ≤ G^[1] g := hd
  have h_loc_1153 : Alg_102 (G^[1] g) y h_loc_18741 := h_le_7333
  have h_le_2078 : ∀ k ≤ d, Alg_102 (G^[2] g) y (h_loc_18741 ^ k) := fun k hk =>
    algebraic_size_pow hR E h_loc_1153 (hk.trans exists_normalized_moment_derivative)
  have h_loc_12384 : h_loc_18741 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => h_loc_18741 ^ (k : ℕ)) :=
    integral_relation_of_scaled_root h_arg_3047 h_arg_11332.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ h_loc_18741) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := invariant_family_algebraic_size hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => h_loc_18741 ^ (k : ℕ)) (h_loc_18741 ^ d) (h_loc_23896 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => h_le_2078 k k.2.le⟩ (h_le_2078 d le_rfl) h_loc_12384
  have hp : ∀ k, Bounded_1 (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, Bounded_1 (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := exists_normalized_moment_derivative.trans (it (by norm_num))
  have h_loc_14487 : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    cubic_sum_le_next_iterate hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have h_ne_zero_1195 : ∀ k, Bounded_1 (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (bounded_mul_prod_erase p q hp hq k) (bounded_pow_1 (bounded_variant_polynomial q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_le_6269 : height_polynomial_bound (G^[5] g) W := hW ▸ monic_relation_size_bound b (exists_normalized_moment_derivative.trans (it (by norm_num))) h_ne_zero_1195
  have h_le_1 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have h_monic_35 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have h_ne_zero_368 : eval_nested_mv_polynomial c X.T (∏ i, q i) ≠ 0 := by
    rw [eval_nested_clear_denominators, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, theta_pos_1⟩ : ∃ ϑ, ϑ = eval_nested_mv_polynomial c X.T (∏ i, q i) * h_loc_18741 := ⟨_, rfl⟩
  have hδ : Alg_102 (G^[6] g) y (eval_nested_mv_polynomial c X.T (∏ i, q i)) := by
    rw [eval_nested_clear_denominators]
    exact alg_of_size_normalized_eval hR E (N := G^[5] g) _ (fun i => alg_111 (h0 5) (h_loc_6340 i))
      (effective_form_bound_mono (by omega) (bounded_variant_polynomial q hq))
  have h_loc_3558 : Alg_102 (G^[7] g) y ϑ := by
    rw [theta_pos_1]
    exact (h_mem_1466 E (G^[6] g) _ _ hδ (alg_111 (it (by norm_num)) h_loc_1153)).2.1
  have ten_101 : ∀ k ≤ d, Alg_102 (G^[8] g) y (ϑ ^ k) := fun k hk =>
    algebraic_size_pow hR E h_loc_3558 (hk.trans (exists_normalized_moment_derivative.trans (it (by norm_num))))
  have h_loc_12779 : IsIntegral (gen (Sum.elim c X.T)) h_loc_18741 := h_arg_3047.isIntegral
  have h_loc_4547 : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := algebraic_over_generators_and_basis X c hS.base ϑ
  have h_loc_15119 := h_loc_4547.isIntegral
  have h_loc_4882 : eval_to_generated_ring c X.T (∏ i, q i) ≠ 0 := fun h => h_ne_zero_368 (by rw [← map_generated_polynomial_eval, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_loc_18741} := by
    rw [theta_pos_1, ← map_generated_polynomial_eval]
    exact adjoin_scaled_singleton _ h_loc_4882 h_loc_18741
  have exists_weighted_homogeneous_monic_relation : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← h_arg_11332, ← IntermediateField.adjoin.finrank h_loc_15119, ← IntermediateField.adjoin.finrank h_loc_12779, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_loc_18741}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (h_loc_2355 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have h_ne_zero_699 : eval_polynomial_mv_polynomial c X.T ϑ W = 0 := by
    have h_loc_5629 : ∀ k : Fin d, eval_nested_mv_polynomial c X.T (b k) * ϑ ^ (k : ℕ) =
        eval_nested_mv_polynomial c X.T (∏ i, q i) ^ d * (a k * h_loc_18741 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : eval_nested_mv_polynomial c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = eval_nested_mv_polynomial c X.T (∏ i, q i) * a k := by
        rw [eval_nested_clear_denominators, eval_nested_clear_denominators]
        exact eval_clear_denominators_1 _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (eval_nested_mv_polynomial c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, theta_pos_1, mul_pow]
      calc _ = eval_nested_mv_polynomial c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * h_loc_18741 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => h_loc_5629 k, ← Finset.mul_sum, ← hsum, theta_pos_1, mul_pow, sub_self]
  have h_loc_5983 : (W.map (eval_to_generated_ring c X.T)).natDegree = d := by
    rw [h_monic_35.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some h_le_1]
  have h_loc_10150 : W.map (eval_to_generated_ring c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_loc_15119) (h_monic_35.map _)
      (minpoly.dvd _ _ (by rw [← eval_rename_option]; exact h_ne_zero_699)) (by rw [h_loc_5983, exists_weighted_homogeneous_monic_relation])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, alg_111 ((it (by norm_num)).trans (hG' g)) h_loc_3558,
    ⟨h_le_6269.1.trans h5, fun k => effective_form_bound_mono h5 (h_le_6269.2 k)⟩, h_monic_35, h_ne_zero_699, ?_, ?_, ?_⟩
  · rw [eval_rename_option, ← Polynomial.derivative_map, h_loc_10150]
    exact (minpoly.irreducible h_loc_15119).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra eva_108
    have is_unit_of_matrix_base_change : a'.map (eval_to_generated_ring c X.T) ≠ 0 := fun h => eva_108 (by
      rw [← map_generated_polynomial_eval, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ is_unit_of_matrix_base_change (by rw [← eval_rename_option]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero h_loc_15119), exists_weighted_homogeneous_monic_relation] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq h_le_1))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => iterate_le_size_add_mul hG h g'
    have h_loc_23187 : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => iterate_mono_of_prime_power_window hG i hg'
    have h_le_7098 : d ≤ G^[8] g' := exists_normalized_moment_derivative.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, h_le_1830, h_arg_4520⟩ := invariant_family_algebraic_size hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (h_loc_23896 _ (hg'.trans (h_loc_23187 8)))
      ⟨by show Fintype.card τ ≤ _; have := h_loc_23187 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => alg_111 (hgg 8) (ten_101 k k.2.le)⟩ (alg_111 (h_loc_23187 8) hx)
      (integral_relation_of_scaled_root h_loc_4547 exists_weighted_homogeneous_monic_relation.le (htop x))
    have hp₂ : ∀ k, Bounded_1 (G^[10] g') (p₂ k) := fun k => (h_arg_4520 k).1
    have hq₂ : ∀ k, Bounded_1 (G^[10] g') (q₂ k) := fun k => (h_arg_4520 k).2.1
    have h_loc_3780 : d ≤ G^[10] g' := h_le_7098.trans (it' (by norm_num))
    have h_le_2922 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      cubic_sum_le_next_iterate hG g' le_rfl
    have h_loc_21736 : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ h_loc_3780
    have h_loc_5274 : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      effective_form_bound_mono (by omega) (bounded_variant_polynomial q₂ hq₂),
      height_bound_of_coeff_bounds _ (by omega) fun k => effective_form_bound_mono (by omega) (bounded_mul_prod_erase p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [eval_nested_clear_denominators, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (h_arg_4520 k).2.2.1
    · rw [h_le_1830, Finset.mul_sum]
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_nested_clear_denominators, eval_nested_clear_denominators, eval_clear_denominators_1 _ a₂ p₂ q₂ (fun k => (h_arg_4520 k).2.2.2) k]
      ring

end w_arith.V.EffectiveForm_1.Field
