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
    MultivariatePolynomial_2.ev K z (rename (fun v : RelationTerm (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem scaled_pair_sum_move_iff {d : ℕ} {P : MvPolynomial (MultivariatePolynomial_2.V d) K}
    (hP : P ∈ supported K {v : MultivariatePolynomial_2.V d | v.2 ≤ m}) :
    ∃ Q : Pol_101 K (fun _ : Fin d => m + 1),
      rename (fun v : RelationTerm (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v wed_100 => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP wed_100)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem witt_matrix_inverse_constraint {P : MvPolynomial (MultivariatePolynomial_2.V 2) K} (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      MultivariatePolynomial_2.ev K (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, height_ratio_le⟩ := MultivariatePolynomial_2.exists_ratfunc_local_filtration (0 : k)
  simp only [map_zero, sub_zero] at hΦ height_ratio_le
  refine height_ratio_le _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (MultivariatePolynomial_2.ev K _ P) ∈ _
  rw [MultivariatePolynomial_2.map_coordinate_eval]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have h_loc_17559 (a) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have h_mem_957 (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun i => W ((MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l] + ε) i)) = MultivariatePolynomial_2.arithmeticAction_1 (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + MultivariatePolynomial_2.arithmeticAction_1 B (fun i => W (ε i)) i) := by
    rw [MultivariatePolynomial_2.witt_action_add, MultivariatePolynomial_2.matrix_action_comp_1, hB, MultivariatePolynomial_2.one_matrix_action]
    funext i
    rw [Pi.add_apply, map_add, hW, MultivariatePolynomial_2.witt_map_action]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := MultivariatePolynomial_2.PolynomialReduction_6.addition_formula_derivatives (Z := W u) (S := ![W u', W l]) (η := MultivariatePolynomial_2.arithmeticAction_1 B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (h_loc_17559 u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact h_loc_17559 _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 hk B (fun i j _ => h_mem_957 i j) i) (by rwa [hsum])
  rw [hsum, ← exists_ad_nilpotent_eigenvector_of_row_pairings] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) I

theorem inverse_matrix_substitution_1 [Infinite k] {Q : Pol_101 K (fun _ : Fin 2 => m + 1)}
    (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m μ₁ μ₂ T (rename (fun v : RelationTerm (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : Mat_100 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : RelationTerm (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (MultivariatePolynomial_2.arithmeticAction_1 (B' b) ![u ^ e * u', l])).toRingHom (eventually_distance_bound_of_rationality p _ K Q)).coeff I := by
    rw [coeff_map, derivation_eq_sum_pderiv_1]
    rfl
  rw [← hwt, hG]
  refine MultivariatePolynomial_2.weighted_coeff_dvd_of_eval_dvd w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : WittCoordinateLift p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have h_loc_25206 (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have h_loc_5629 (J : Mat_100 (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := witt_matrix_inverse_constraint hP b hB he hu hu' hl h_loc_25206
  rw [eval_reindex_relation_terms, exists_eval_sub_eq_sum _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [h_loc_5629]
  all_goals rfl

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_1
