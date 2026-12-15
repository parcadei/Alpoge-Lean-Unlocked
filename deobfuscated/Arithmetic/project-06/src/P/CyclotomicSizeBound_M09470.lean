module
public import P.ResidueEvaluationCondition_M28601
public import P.Sized_M89556
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open Polynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14
open Fintype (card)

namespace CommonModulusApproximation

section CommonModulusApproximation_1
variable {ν : Type}

theorem sized_prod_finset {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, Sized_1 d b (f i)) : Sized_1 (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Bounded_1 0 (1 : MvPolynomial ν ℤ) := by
      simpa using bombieri_lang_height_conjecture_1.bounded_int_const (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using sized_const h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := sized_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact sized_mono h (by ring_nf; omega) (by ring_nf; omega)

theorem sized_pow_1 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized_1 d b F) (k : ℕ) :
    Sized_1 (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := sized_prod_finset (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem sized_weighted_sum {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, Sized_1 d b (M i)) :
    Sized_1 d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show bombieri_lang_height_conjecture_1.coefficient_height _ ≤ _
    refine (bombieri_lang_height_conjecture_1.coefficient_height_sum_le_2 _ _).trans ?_
    calc ∑ i ∈ s, bombieri_lang_height_conjecture_1.coefficient_height (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (bombieri_lang_height_conjecture_1.coefficient_height_mul_le _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', bombieri_lang_height_conjecture_1.coefficient_height_monomial_le]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem sized_map_rename {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized_1 d b F) (f : ν → ν') :
    Sized_1 d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact bombieri_lang_height_conjecture_1.bounded_rename_of_le (hF.2 k) f⟩

end CommonModulusApproximation_1

section MonicPolynomialSystem
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem map_quadratic_form {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular_1 c t ϑ ↔ eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 ∧ eval_polynomial_mv_polynomial c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [MonicPolynomialSystem.Regular_1, MonicPolynomialSystem.exists_geometric_bound_of_generators, guard, eval_polynomial_mv_polynomial, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem denominator_ne_zero_of_guard_ne_zero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : eval_polynomial_mv_polynomial c t ϑ (guard 𝒮) ≠ 0) : eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, eval_polynomial_mv_polynomial, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def cyc_100 (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem cyclotomic_eval_eq_aeval {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0) :
    eval_polynomial_mv_polynomial c t ϑ (cyc_100 𝒮 P g) = MvPolynomial.aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) P * eval_polynomial_mv_polynomial c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [cyc_100, eval_polynomial_mv_polynomial, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have exists_weighted_homogeneous_monic_relation : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at exists_weighted_homogeneous_monic_relation ⊢
  simp only [eval_polynomial_mv_polynomial] at hB
  simp only [MonicPolynomialSystem.exists_geometric_bound_of_generators, eval_polynomial_mv_polynomial, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB exists_weighted_homogeneous_monic_relation]
  simp [eval_nested_mv_polynomial]
  field_simp

def embedded_variable_polynomial (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem eval_coordinate_difference_2 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    eval_polynomial_mv_polynomial c t ϑ (embedded_variable_polynomial 𝒮 e j) = eval_polynomial_mv_polynomial c t ϑ (𝒮.A (.inl (e j))) - t j * eval_polynomial_mv_polynomial c t ϑ 𝒮.B := by
  simp [embedded_variable_polynomial, eval_polynomial_mv_polynomial, eval_nested_mv_polynomial]

def insert_empty_variables (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem eval_insert_empty_variables {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    eval_polynomial_mv_polynomial (Sum.elim c Empty.elim) t ϑ (insert_empty_variables F) = eval_polynomial_mv_polynomial c t ϑ F := by
  unfold eval_polynomial_mv_polynomial insert_empty_variables
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [eval_nested_mv_polynomial]
  · rcases i with i | i <;> simp [eval_nested_mv_polynomial]

end MonicPolynomialSystem

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem guard_size_bound {g : ℕ} (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B) (hA : ∀ l, Sized_1 g g (𝒮.A l)) :
    Sized_1 (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := sized_mul (sized_derivative hW)
    (sized_prod_finset Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => sized_mul (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem system_polynomial_size_bound {g : ℕ} (hB : Sized_1 g g 𝒮.B) (hA : ∀ l, Sized_1 g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : Bounded_1 g P) :
    Sized_1 ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (cyc_100 𝒮 P g) := by
  refine sized_weighted_sum _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (bombieri_lang_height_conjecture_1.support_coord_le_total_degree P hα l).trans hP.1
  have height_bound_prod := sized_prod_finset Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    sized_mono (sized_pow_1 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have ten_101 := sized_mono (sized_pow_1 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := sized_mul height_bound_prod ten_101
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem coordinate_minor_size_bound {g : ℕ} (hB : Sized_1 g g 𝒮.B) (hA : ∀ l, Sized_1 g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    Sized_1 g (g + 3) (embedded_variable_polynomial 𝒮 e j) := by
  have hX : Sized_1 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    sized_const (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
  have h := sized_mul hX hB
  exact sized_sub (sized_mono (hA _) le_rfl (by omega)) (sized_mono h (by omega) (by omega))

theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have h_lt_382 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ h_lt_382
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ power_growth_bound a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end CommonModulusApproximation

open CommonModulusApproximation in
theorem polynomial_size_estimate_2 : residue_specialization_condition := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : Sized_1 g g 𝒮.W := hW
  have hB' : Sized_1 g g 𝒮.B := hB
  have hA' : ∀ l, Sized_1 g g (𝒮.A l) := hA
  set x := a + g + 2 with h_arg_1444
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have h_loc_14487 : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => insert_empty_variables (guard 𝒮),
    Sum.elim (fun i => insert_empty_variables (cyc_100 𝒮 (ρ i) g)) (fun j => insert_empty_variables (embedded_variable_polynomial 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine sized_mono (sized_map_rename (guard_size_bound 𝒮 hW' hB' hA') _) (le_majorant_of_le_pow_1 hG g ?_) (le_majorant_of_le_pow_1 hG g ?_)
    · rw [← h_arg_1444, h_loc_14487]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← h_arg_1444, h_loc_14487]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine sized_mono (sized_map_rename (system_polynomial_size_bound 𝒮 hB' hA' (hρ i)) _) (le_majorant_of_le_pow_1 hG g ?_)
        (le_majorant_of_le_pow_1 hG g ?_)
      · rw [← h_arg_1444, h_loc_14487]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← h_arg_1444, h_loc_14487]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine sized_mono (sized_map_rename (coordinate_minor_size_bound 𝒮 hB' hA' e j) _) (le_majorant_of_le_pow_1 hG g ?_)
        (le_majorant_of_le_pow_1 hG g ?_)
      · rw [← h_arg_1444, h_loc_14487]; nlinarith
      · rw [← h_arg_1444, h_loc_14487]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j h_ne_zero_699 hD
      rw [eval_insert_empty_variables] at hD
      obtain ⟨h_lt_505, ht⟩ := h ((map_quadratic_form 𝒮 c t ϑ).2 ⟨h_ne_zero_699, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [eval_insert_empty_variables, cyclotomic_eval_eq_aeval 𝒮 c t ϑ _ (hρ i).1 (denominator_ne_zero_of_guard_ne_zero 𝒮 (.inr i) hD), h_lt_505 i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [eval_insert_empty_variables, eval_coordinate_difference_2]
        have hB0 := denominator_ne_zero_of_guard_ne_zero 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [MonicPolynomialSystem.exists_geometric_bound_of_generators] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨h_ne_zero_699, hD⟩ := (map_quadratic_form 𝒮 c t ϑ).1 hreg
      have hD' : eval_polynomial_mv_polynomial (Sum.elim c Empty.elim) t ϑ (insert_empty_variables (guard 𝒮)) ≠ 0 := by rwa [eval_insert_empty_variables]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := denominator_ne_zero_of_guard_ne_zero 𝒮 (.inr i) hD
        have h2 := h (.inl i) h_ne_zero_699 hD'
        simp only [Sum.elim_inl] at h2
        rw [eval_insert_empty_variables, cyclotomic_eval_eq_aeval 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := denominator_ne_zero_of_guard_ne_zero 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) h_ne_zero_699 hD'
        simp only [Sum.elim_inr] at h2
        rw [eval_insert_empty_variables, eval_coordinate_difference_2, sub_eq_zero] at h2
        simp only [MonicPolynomialSystem.exists_geometric_bound_of_generators]
        rw [div_eq_iff hB0, h2]
end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
