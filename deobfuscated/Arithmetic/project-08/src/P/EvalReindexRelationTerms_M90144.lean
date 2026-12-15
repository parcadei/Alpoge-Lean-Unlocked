module
public import P.ExistsUniformTraceBound_M44118
public import Q.AdditionFormulaDerivatives_M63779

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_1
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem eval_reindex_relation_terms {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : WittCoordinateLift p (Fin d) S)
    (Q : Pol_101 K (fun _ : Fin d => m + 1)) :
    MultivariatePolynomial_2.ev K z (rename (fun v : RelationTerm (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [MultivariatePolynomial_2.ev, aeval_rename]
  rfl

theorem scaled_pair_sum_move_iff {d : ℕ} {P : MvPolynomial (MultivariatePolynomial_2.V d) K} (hP : P ∈ supported K {v : MultivariatePolynomial_2.V d | v.2 ≤ m}) :
    ∃ Q : Pol_101 K (fun _ : Fin d => m + 1), rename (fun v : RelationTerm (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v wed_100 => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP wed_100
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem witt_matrix_inverse_constraint {P : MvPolynomial (MultivariatePolynomial_2.V 2) K} (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ MultivariatePolynomial_2.ev K (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, exists_mvpolynomial_of_bivariate, hunit, hdvd⟩ := MultivariatePolynomial_2.exists_ratfunc_local_filtration (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact exists_mvpolynomial_of_bivariate _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have h_cont_42 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_loc_17559 : ∀ a, MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (W a) := fun a j _ => by rw [h_cont_42, zero_mul]; exact exists_mvpolynomial_of_bivariate _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun i => W ((MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l] + ε) i)) = MultivariatePolynomial_2.arithmeticAction_1 (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + MultivariatePolynomial_2.arithmeticAction_1 B (fun i => W (ε i)) i) := by
    rw [MultivariatePolynomial_2.witt_action_add, MultivariatePolynomial_2.matrix_action_comp_1, hB, MultivariatePolynomial_2.one_matrix_action]
    funext i
    rw [Pi.add_apply, map_add, hW, MultivariatePolynomial_2.witt_map_action]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := MultivariatePolynomial_2.PolynomialReduction_6.addition_formula_derivatives (Z := W u) (S := ![W u', W l]) (η := MultivariatePolynomial_2.arithmeticAction_1 B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (h_loc_17559 u) (by rw [h_cont_42, hu])
    (fun i => by fin_cases i <;> exact h_loc_17559 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← exists_ad_nilpotent_eigenvector_of_row_pairings] at key
    have := MultivariatePolynomial_2.map_coordinate_eval φ (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [h_cont_42, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (exists_mvpolynomial_of_bivariate c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mat_100 dep) : ℕ := Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) I

theorem inverse_matrix_substitution_1 [Infinite k] {Q : Pol_101 K (fun _ : Fin 2 => m + 1)}
    (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m μ₁ μ₂ T (rename (fun v : RelationTerm (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : Mat_100 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : WittCoordinateLift p (Fin 2) k[X] := MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l] with hx
  set w : RelationTerm (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (eventually_distance_bound_of_rationality p _ K Q)).coeff I := by
    rw [coeff_map, derivation_eq_sum_pderiv_1]; rfl
  rw [hG]
  refine MultivariatePolynomial_2.weighted_coeff_dvd_of_eval_dvd w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : WittCoordinateLift p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_loc_9653 : ∀ v : RelationTerm (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := witt_matrix_inverse_constraint hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [eval_reindex_relation_terms, exists_eval_sub_eq_sum x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [h_loc_9653]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_1
