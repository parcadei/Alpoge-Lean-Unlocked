module
public import P.NumberFieldPolynomialCondition_M04412
public import P.ExistsCommonPolynomialDenominator_M43471
public import P.CoefficientHeightMonomialLe_M81379

public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 w_arith.V.ArithmeticReduction w_arith.V.ArithmeticReduction.PolynomialMonomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

section CommonModulusApproximation_1
open MvPolynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
variable {σ τ : Type}

private def nested_poly_size (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, coefficient_height (q.coeff k)

private def polynomial_over_mv_polynomial_degree_condition (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ nested_poly_size q ≤ 2 ^ n

private theorem nested_size_eq_sum_of_support_subset {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : nested_poly_size q = ∑ k ∈ S, coefficient_height (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, coefficient_height_zero]

private theorem nested_poly_size_add_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    nested_poly_size (p + q) ≤ nested_poly_size p + nested_poly_size q := by
  classical
  rw [nested_size_eq_sum_of_support_subset (Polynomial.support_add (p := p) (q := q)),
    nested_size_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := q.support)),
    nested_size_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact coefficient_height_add_le _ _

private theorem nested_poly_size_sum_le {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    nested_poly_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, nested_poly_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [nested_poly_size]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nested_poly_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem nested_poly_size_monomial (k : ℕ) (c : MvPolynomial σ ℤ) :
    nested_poly_size (Polynomial.monomial k c) = coefficient_height c := by
  rw [nested_size_eq_sum_of_support_subset (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem nested_poly_size_mul_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    nested_poly_size (p * q) ≤ nested_poly_size p * nested_poly_size q := by
  calc nested_poly_size (p * q)
      = nested_poly_size (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coefficient_height (p.coeff i) * coefficient_height (q.coeff j) :=
        (nested_poly_size_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
          (nested_poly_size_sum_le _ _).trans <| Finset.sum_le_sum fun j _ =>
            (nested_poly_size_monomial _ _).trans_le (coefficient_height_mul_le _ _)
    _ = nested_poly_size p * nested_poly_size q := by rw [nested_poly_size, nested_poly_size, Finset.sum_mul_sum]

private theorem coefficient_height_rename_le (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coefficient_height (rename f P) ≤ coefficient_height P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, coefficient_height_monomial_le]

private theorem effective_form_bound_mono {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : Bounded_1 m P) :
    Bounded_1 n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mv_polynomial_mul_bounded_add {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 m P)
    (hQ : Bounded_1 n Q) :
    Bounded_1 (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_pow_1 {n : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 n P) (k : ℕ) :
    Bounded_1 (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mv_polynomial_mul_bounded_add ih hP

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (coefficient_height_monomial_le (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem bounded_rename_of_le {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 n P) :
    Bounded_1 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (coefficient_height_rename_le f P).trans hP.2⟩

private theorem polynomial_condition_mono_1 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : polynomial_over_mv_polynomial_degree_condition m q) : polynomial_over_mv_polynomial_degree_condition n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem graded_condition_mul {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : polynomial_over_mv_polynomial_degree_condition m p) (hq : polynomial_over_mv_polynomial_degree_condition n q) : polynomial_over_mv_polynomial_degree_condition (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (nested_poly_size_mul_le p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem nested_bound_one : polynomial_over_mv_polynomial_degree_condition 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, nested_poly_size_monomial, coefficient_height_one]; simp

private theorem nested_bound_pow {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : polynomial_over_mv_polynomial_degree_condition n q)
    (k : ℕ) :
    polynomial_over_mv_polynomial_degree_condition (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact nested_bound_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact graded_condition_mul ih hq

private theorem bounded_nested_constant {n : ℕ} {c : MvPolynomial σ ℤ} (hc : Bounded_1 n c) :
    polynomial_over_mv_polynomial_degree_condition n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, nested_poly_size_monomial]; exact hc.2

private theorem nested_bound_rename {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : polynomial_over_mv_polynomial_degree_condition n q) :
    polynomial_over_mv_polynomial_degree_condition n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [nested_size_eq_sum_of_support_subset (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact coefficient_height_rename_le f _

private theorem nested_bound_of_height_bound {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) :
    polynomial_over_mv_polynomial_degree_condition (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [nested_size_eq_sum_of_support_subset (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), coefficient_height (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem height_bound_of_nested_bound {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : polynomial_over_mv_polynomial_degree_condition n q) :
    height_polynomial_bound n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => coefficient_height (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq coefficient_height_zero).trans (Nat.zero_le _)

end CommonModulusApproximation_1

section Cover
open MvPolynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
variable {γ Φ B : Type} {s : ℕ}

private theorem bounded_nested_height_polynomial {g : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (h_le_2620 : ∀ f, height_polynomial_bound g (𝓜.el f))
    (f : Φ) :
    polynomial_over_mv_polynomial_degree_condition (2 * g) (parameter_polynomial_2 𝓜 f) :=
  nested_bound_rename _ (nested_bound_of_height_bound (h_le_2620 f))

private theorem weighted_polynomial_bound_shift {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : Bounded_1 g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : polynomial_over_mv_polynomial_degree_condition m P) :
    polynomial_over_mv_polynomial_degree_condition ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (auxiliary_variable_polynomial_transform dl a b k j z P) :=
  graded_condition_mul (bounded_nested_constant (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (bounded_rename_of_le _ hdl) _)
    (bounded_pow_1 (degree_coeff_bound_variable _) _)) (bounded_pow_1 (degree_coeff_bound_variable _) _))) hP

private theorem weighted_degree_cubic_bound {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem polynomial_family_degree_le {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, admissible_family_condition g (κ f)) : polynomial_family_degree κ ≤ g * (g * g + g) :=
  calc polynomial_family_degree κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem cubic_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, ten_101⟩, exists_strip_exp_power⟩ := hG
  have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (ten_101 b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (ten_101 g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have h_loc_9582 : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul h_loc_9582 hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := ten_101 _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (homogeneous_component_eq_self_1 g) (by norm_num)
    _ ≤ G' g := exists_strip_exp_power g

private theorem admissible_family_size_bound {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → AdmissiblePolynomialFamily Φ B s) {l D g : ℕ}
    (h_arg_14705 : projective_coset_condition g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, admissible_family_condition g (κ f)) :
    invariant_family_polynomial_bounds (G' g) (exists_ring_model_of_galois_rat_func 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, h_le_2620, -⟩ := h_arg_14705
  have hb := polynomial_family_degree_le κ (by omega) (by omega) hκ
  have hM := cubic_le_lift hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      polynomial_over_mv_polynomial_degree_condition (8 * (g + 2) ^ 3) q → height_polynomial_bound (G' g) q := fun hq =>
    height_bound_of_nested_bound (polynomial_condition_mono_1 hM hq)
  have h_loc_19880 := bounded_nested_height_polynomial 𝓜 h_le_2620
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (bounded_pow_1 (bounded_rename_of_le _ hdl) _)
      (bounded_pow_1 (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (degree_coeff_bound_variable _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact height_bound_of_nested_bound (polynomial_condition_mono_1 (by nlinarith)
      (nested_bound_rename _ (nested_bound_of_height_bound hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact polynomial_condition_mono_1 (weighted_degree_cubic_bound (by omega) hb (by omega) (by nlinarith))
        (weighted_polynomial_bound_shift hdl _ _ 1 _ 0 (h_loc_19880 _))
    · exact polynomial_condition_mono_1 (weighted_degree_cubic_bound (by omega) hb (by omega) (by nlinarith))
        (weighted_polynomial_bound_shift hdl _ _ 2 _ 0 (graded_condition_mul (h_loc_19880 _) (h_loc_19880 _)))
    · exact polynomial_condition_mono_1 (weighted_degree_cubic_bound (by omega) hb (by omega) (by nlinarith))
        (weighted_polynomial_bound_shift hdl _ _ 0 _ 1 nested_bound_one)
    · have := he i
      exact polynomial_condition_mono_1 (weighted_degree_cubic_bound (by omega) hb (by omega) (by nlinarith))
        (weighted_polynomial_bound_shift hdl _ _ 1 _ (-(κ f).e i) (h_loc_19880 _))
    · have := he i
      exact polynomial_condition_mono_1 (weighted_degree_cubic_bound (by omega) hb (by omega) (by nlinarith))
        (weighted_polynomial_bound_shift hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (h_loc_19880 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact polynomial_condition_mono_1 (weighted_degree_cubic_bound (by omega) hb (by omega) hm)
      (weighted_polynomial_bound_shift hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (graded_condition_mul (nested_bound_pow (h_loc_19880 _) l) (nested_bound_pow (h_loc_19880         _) D)))

end Cover

section Properties
open Ari_102.Pri_101.PolynomialElimination_2
variable {γ Φ B : Type} {s : ℕ}

private theorem witt_vector_polynomial_relation (𝓜 : ProjectiveImageCriterion γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s)
    (l D : ℕ) :
    (∀ I, projective_ideal_condition 𝓜 I → (exists_ring_model_of_galois_rat_func 𝓜 κ l D).IsIntegralPlanePresentation I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) Q R,
      (κ f).CommonFormallyEtaleHypersurfaceChart 𝓜 l D p n c Q R → (exists_ring_model_of_galois_rat_func 𝓜 κ l D).CommonFormallyEtaleHypersurfaceChart p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      eval_nested_mv_polynomial c x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D ≠ 0 ∧ eval_polynomial_mv_polynomial c x ϑ (exists_ring_model_of_galois_rat_func 𝓜 κ l D).W = 0 ∧
        (∀ f i, eval_polynomial_mv_polynomial c x ϑ ((exists_ring_model_of_galois_rat_func 𝓜 κ l D).z f i) / eval_nested_mv_polynomial c x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D =
          (κ f).tower_1 𝓜 v u i) ∧
        ∀ f, eval_polynomial_mv_polynomial c x ϑ ((exists_ring_model_of_galois_rat_func 𝓜 κ l D).β f) / eval_nested_mv_polynomial c x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D =
          (κ f).local_exponent_sum_sub_correction 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change eval_nested_mv_polynomial c x (exists_common_polynomial_denominator _ _ _) = 0
      rw [eval_nested_product_pow, h, zero_pow (by omega), zero_mul])
    have hW' : eval_polynomial_mv_polynomial c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← eval_nested_map_coordinates]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * eval_polynomial_mv_polynomial c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change eval_polynomial_mv_polynomial c x Θ (Polynomial.derivative (𝓜.W.map recursive_witt_coordinate_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, eval_nested_map_coordinates]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW int_109 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    have h_loc_14607 : IsUnit (eval_nested_mv_polynomial c' x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_loc_23688 := h_loc_14607
    change IsUnit (eval_nested_mv_polynomial c' x (exists_common_polynomial_denominator _ _ _)) at h_loc_23688
    rw [eval_nested_product_pow, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_loc_23688
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_loc_23688
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * eval_polynomial_mv_polynomial c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have wed_100 : ∀ f, eval_nested_mv_polynomial c' (x ∘ Sum.inl) 𝓜.dl * v f = eval_polynomial_mv_polynomial c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : eval_polynomial_mv_polynomial c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← eval_nested_map_coordinates]; exact hW
    have hZ' : Z = (κ f).tower_1 𝓜 v u := funext fun i => h_loc_14607.mul_left_cancel ((int_109 i).trans
      (tower_eval_clear_denominators 𝓜 wed_100 u hx (κ f) (by omega) (abs_exponent_le_family_degree κ f) i))
    have hβ' : β = (κ f).local_exponent_sum_sub_correction 𝓜 l D v u := h_loc_14607.mul_left_cancel (hβ.trans
      (weighted_eval_clear_denominators 𝓜 wed_100 u hx (κ f) (by omega) (order_le_family_degree κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' wed_100
  · intro F _ c t ϑ v u hdl hW wed_100 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl * v f =
        eval_polynomial_mv_polynomial c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact wed_100
    have hD : eval_nested_mv_polynomial c x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D ≠ 0 := by
      change eval_nested_mv_polynomial c x (exists_common_polynomial_denominator _ _ _) ≠ 0
      rw [eval_nested_product_pow, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change eval_polynomial_mv_polynomial c x ϑ (𝓜.W.map recursive_witt_coordinate_polynomial) = 0
      rw [eval_nested_map_coordinates]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact tower_eval_clear_denominators 𝓜 hv' u hx (κ f) (by omega) (abs_exponent_le_family_degree κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact weighted_eval_clear_denominators 𝓜 hv' u hx (κ f) (by omega) (order_le_family_degree κ f)

end Properties

theorem polynomial_lift_invariant_holds : polynomial_lift_invariant := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g h_arg_14705 hg hκ
  exact ⟨exists_ring_model_of_galois_rat_func 𝓜 κ l D, admissible_family_size_bound hG 𝓜 κ h_arg_14705 hg hκ, witt_vector_polynomial_relation 𝓜 κ l D⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
