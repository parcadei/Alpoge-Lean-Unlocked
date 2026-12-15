import P.ExistsUniversalSupportPolynomial_M44696
import P.MapUniversalWittPolynomial_M47639

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialRelations_6
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

private theorem total_degree_pderiv_le_of_le_succ {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def witt_weight_filtration (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (Pol_101 S fun _ : μ => m + 1) :=
  ring_filtration_of_submodules p m fun n _ => witt_evaluation_submodule p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem coeff_mem_witt_evaluation_submodule {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : Pol_101 S fun _ : μ => m + 1} :
    f ∈ witt_weight_filtration p m K w c n ↔ ∀ d, f.coeff d ∈ witt_evaluation_submodule p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem witt_weight_filtration_multiplicative [CharP K p] (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S) (c : ℕ) :
    MultiplicativeAlgebraFiltration (witt_weight_filtration p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := special_linear p K (m + 1) η S w
  refine multiplicative_filtration_of_submodules (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem constant_mem_witt_weight_filtration {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ witt_evaluation_submodule p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : Pol_101 S fun _ : μ => m + 1) ∈ witt_weight_filtration p m K w c n := by
  classical
  rw [coeff_mem_witt_evaluation_submodule]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem variable_mem_witt_weight_filtration [CharP K p] (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : RelationTerm fun _ : μ => m + 1) : (X v : Pol_101 S fun _ : μ => m + 1) ∈ witt_weight_filtration p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := special_linear p K (m + 1) η S w
  rw [coeff_mem_witt_evaluation_submodule]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem witt_eval_coeff_mem (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* finite_polynomial_family m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      witt_evaluation_submodule p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine constant_mem_witt_weight_filtration ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem witt_coeff_mem_explicit (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : bounded_adjoin_representation p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ witt_evaluation_submodule p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := special_linear p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem witt_matrix_lift_bound (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {η : Type} (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1)
    (I : Mat_100 fun _ : κ => m + 1) (d : Mat_100 fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (Pol_101 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (lift_witt_coordinates_1 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : MultiplicativeAlgebraFiltration (witt_weight_filtration p m K (μ := ν × A) w c) := witt_weight_filtration_multiplicative special_linear w c
  obtain ⟨hmono, h1, -⟩ := special_linear p K (m + 1) η S w
  have h_loc_14813 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (finite_polynomial_family m S ν κ A)}, δ ≤ γ + γ' →
      GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 γ a →
      GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 γ' b →
      GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => GradedFractionGenerators.mono hΦ h (GradedFractionGenerators.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)) b) := fun b =>
    witt_eval_coeff_mem w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ witt_evaluation_submodule p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s) := fun s hs =>
    witt_eval_coeff_mem w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => witt_coeff_mem_explicit special_linear (hx l).1 hj
  have hV : ∀ l a, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => witt_coeff_mem_explicit special_linear ((hx l).2 a) hj
  have hu : ∀ a : κ, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 0
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := fun a =>
    GradedFractionGenerators.exists_universal_support_polynomial hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (witt_subset_coordinate (m := m) ρ x v A q)) := fun q =>
    GradedFractionGenerators.witt_constant_map_identity (κ := κ) (ω := 0) _ fun j hj => by
      rw [witt_subset_coordinate, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine variable_mem_witt_weight_filtration special_linear ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-1) (witt_row_polynomial (m := m) v A l) :=
    fun l => GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => h_loc_14813 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (finite_polynomial_family m S ν κ A),
      (∀ l, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A))) z F) :=
    fun z hz F hF => GradedFractionGenerators.graded_fraction_generators_aeval hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l) + witt_row_polynomial (m := m) v A l) :=
    fun l => (GradedFractionGenerators.add hSub hΦ (hX l) (hfr l)).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, GradedFractionGenerators p m (witt_weight_filtration p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (lift_witt_coordinates_1 ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [lift_witt_coordinates_1, Sum.elim_inl]
      exact GradedFractionGenerators.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [lift_witt_coordinates_1, Sum.elim_inr]
      refine (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.fg_adjoin_and_is_transcendence_basis hSub hΦ (GradedFractionGenerators.fg_adjoin_and_is_transcendence_basis hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact GradedFractionGenerators.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact GradedFractionGenerators.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact GradedFractionGenerators.pol_100 hSub hΦ _ _ fun l _ =>
          h_loc_14813 (by linarith) (hE _ hX _ ((total_degree_pderiv_le_of_le_succ _ _).trans (hρ i))) (hfr l)
      · exact GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => h_loc_14813 (δ := -((k : ℤ) + 1)) (by linarith)
          (GradedFractionGenerators.pol_100 hSub hΦ _ _ fun l _ => h_loc_14813 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((total_degree_pderiv_le_of_le_succ _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => h_loc_14813 (by linarith) (hT _) (hu a)
  have h_monic_17 := GradedFractionGenerators.graded_witt_substitution_bound hSub hΦ (fun _ => -((k : ℤ) + 1)) (lift_witt_coordinates_1 ρ x v A) exists_ad_nilpotent_eigenvector_of_row_pairings I' I
  rw [coeff_mem_witt_evaluation_submodule] at h_monic_17
  refine hmono ?_ (h_monic_17 d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (RelationTerm fun _ : κ => m + 1) → ℤ) I = 0 := by simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have exists_mvpolynomial_of_bivariate : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have int_109 : (c : ℤ) * (Finsupp.weight (0 : (RelationTerm fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have matrix_comparison_of_local_data : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have h_loc_7681 : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast exists_mvpolynomial_of_bivariate
    have projection_intertwines_matrix : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW matrix_comparison_of_local_data)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_7681 projection_intertwines_matrix
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr int_109
  push_cast at this ⊢
  linarith

end Frame

end w_arith.FixedDegree_1.PolynomialRelations_6
