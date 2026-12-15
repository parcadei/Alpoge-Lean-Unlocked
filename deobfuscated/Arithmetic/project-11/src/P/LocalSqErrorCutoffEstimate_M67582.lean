import P.ValuationExtensionBound_M73091
import P.HeightZero_M05433

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

namespace valuation_extension_polynomial_estimate

def restricted_jacobian {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem exists_derivations_diagonal_on_complement {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (restricted_jacobian T q).det else 0 := by
  refine ⟨fun k => ∑ l, (restricted_jacobian T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (restricted_jacobian T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (restricted_jacobian T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [restricted_jacobian, mul_comm] using h
  · simpa [restricted_jacobian, mul_comm, hkj, Ne.symm hkj] using h

theorem restricted_jacobian_det_ne_zero {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : polynomial_coordinate_family_condition T q x) :
    aeval x (restricted_jacobian T q).det ≠ 0 := by
  intro dif_105
  set M := (restricted_jacobian T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← dif_105, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.sum_eq_sum_compl_of_zero T _ fun l hl => by simp [w, hl]]
    have h_loc_18471 := congrFun wed_100 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, restricted_jacobian, Matrix.of_apply,
      Pi.zero_apply] at h_loc_18471
    rw [← h_loc_18471]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine height_cons_one_le_sum (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def local_sq_error_cutoff_estimate {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def indexed_elimination_polynomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, local_sq_error_cutoff_estimate T ρ h j ^ (β j : ℕ)

theorem bounded_elimination_coefficients {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, Bounded_1 g (ρ i)) (hh : Bounded_1 g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded_1 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (indexed_elimination_polynomial T ρ h β) := by
  have hgen : ∀ j, Bounded_1 g (local_sq_error_cutoff_estimate T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hg (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable
        _)
  have := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ
      (fun j => local_sq_error_cutoff_estimate T ρ h j ^ (β j : ℕ)) fun j _ =>
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (hgen j) (β j : ℕ))
  simpa [indexed_elimination_polynomial] using this

theorem subst_indexed_elimination_polynomial {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    MultivariateArithmetic.exponential_integrability_inequality.subst p (indexed_elimination_polynomial T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => MultivariateArithmetic.exponential_integrability_inequality.subst p (ρ i))
      (fun o : Option T => o.elim (MultivariateArithmetic.exponential_integrability_inequality.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, indexed_elimination_polynomial, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [local_sq_error_cutoff_estimate]

def rational_shadow_estimate {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem bounded_rational_shadow {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, Bounded_1 b (y β)) :
    Bounded_1 (b + card J * D + card (J → Fin (D + 1))) (rational_shadow_estimate y) := by
  have h_monic_17 : ∀ β : J → Fin (D + 1), Bounded_1 (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (hy β) _) (h_monic_17 β)
  simpa [rational_shadow_estimate] using this

theorem eval_coefficient_table {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MultivariateArithmetic.exponential_integrability_inequality.subst p (rational_shadow_estimate y) =
        MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.polynomial_of_coeff_table fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.polynomial_of_coeff_table _),
      MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.aeval_coeff_table]
  simp only [rational_shadow_estimate, map_sum, map_mul, map_prod, map_pow, MultivariateArithmetic.exponential_integrability_inequality.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def filtration_estimate_of_indep {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def middle_variable_coefficient {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename filtration_estimate_of_indep V)).coeff β

theorem map_sum_equiv_rename {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename filtration_estimate_of_indep V)) = sumAlgEquiv κ N O (MultivariateArithmetic.exponential_integrability_inequality.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add P Q hP hQ =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [filtration_estimate_of_indep]

theorem coeff_subst_equiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : MultivariateArithmetic.exponential_integrability_inequality.subst p (middle_variable_coefficient V β) = (sumAlgEquiv κ N O
        (MultivariateArithmetic.exponential_integrability_inequality.subst p V)).coeff β := by
  rw [← map_sum_equiv_rename, coeff_map]
  rfl

theorem aeval_sum_alg_equiv {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem evaluate_elimination_at_solution {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : polynomial_coordinate_family_condition T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (h_ne_zero_699 : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have eva_108 : W' ≠ 0 := fun h => h_ne_zero_699 ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, stable_subspace_of_commuting_span⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 eva_108)
  obtain ⟨DualDerivationBasis, h_loc_9630⟩ := exists_derivations_diagonal_on_complement T q
  have key := MultivariateArithmetic.GrowthDualityHypotheses.Pol_100.polynomial_elimination_condition_holds_3 (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (restricted_jacobian T q).det DualDerivationBasis (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (restricted_jacobian_det_ne_zero T q x hx) h_loc_9630
    (by rw [hW', aeval_sum_alg_equiv]; exact hW)
        (fun β' hβ' => stable_subspace_of_commuting_span β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem auxiliary_index_card_le {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := hS
  have ten_101 : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (h_le_3110 b)
  have homogeneous_component_eq_self_1 : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := ten_101 b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_loc_17611 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := ten_101 g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using ten_101 g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (ten_101 M L _ le_rfl (by nlinarith))
  have h_loc_3028 : G M ≤ G (G M) := by have := homogeneous_component_eq_self_1 (G M); omega
  have h_loc_18716 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have differential_eq := hmono hg₁
    have := homogeneous_component_eq_self_1 (G (G M))
    change _ ≤ G (G (G M))
    omega
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => by have := homogeneous_component_eq_self_1 b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (show 4 ≤ 9 by norm_num) g).trans (exists_strip_exp_power g))

end valuation_extension_polynomial_estimate

open valuation_extension_polynomial_estimate in
theorem number_field_polynomial_hypothesis_holds_2 : polynomial_estimate_of_step_and_bounded_kernel := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have h_le_1312 : ∀ i, Bounded_1 (g + 1) (ρ i) :=
      fun i => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.le_succ g) (hρ i)
  have hh₀ : Bounded_1 (g + 1) h := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.le_succ g) hh
  have blo_104 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have noe_100 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded_1 n (indexed_elimination_polynomial T ρ h β) :=
      fun β => by
    simpa [blo_104] using bounded_elimination_coefficients T ρ h (Nat.le_add_left 1 g) h_le_1312 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.split_polynomial_variables (indexed_elimination_polynomial T ρ h β)).coeff
        m with hA
  have h_loc_10305 : ∀ m β, aeval p (A m β) = (MultivariateArithmetic.exponential_integrability_inequality.subst p (indexed_elimination_polynomial T ρ h β)).coeff
      m :=
    fun m β => (MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.coeff_subst_eq_aeval _ _ _).symm
  have h_loc_18314 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, blo_104]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, h_loc_11045⟩ := MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.exists_nonzero_relation_of_card_lt
      (fun β => MultivariateArithmetic.exponential_integrability_inequality.subst p (indexed_elimination_polynomial T ρ h β)) n
    (fun β m i
        hi => by
          rw [MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.coeff_subst_eq_aeval,
              MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.coeff_split_eq_zero _ m i
                  ((noe_100 β).1.trans_lt hi),
                          map_zero])
    h_loc_18314
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) h_loc_11045
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_loc_10305, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, h_loc_8005⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (Nat.le_add_left _ _)
          (MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.bounded_split_coeff (noe_100 β) m)) hex
  have hsum : ∑ β, aeval p (y β) • MultivariateArithmetic.exponential_integrability_inequality.subst p (indexed_elimination_polynomial T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← h_loc_8005 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_loc_10305, mul_comm]
  have h_ne_zero_699 : MultivariateArithmetic.exponential_integrability_inequality.subst p (rational_shadow_estimate y) ≠ 0 := by
    rw [eval_coefficient_table]
    exact MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.polynomial_of_coeff_table_ne_zero
        fun h0 => hβ₀ (congrFun h0 β₀)
  have h_loc_23796 : aeval (Sum.elim (fun j : {i // i ∉ T} => MultivariateArithmetic.exponential_integrability_inequality.subst p (ρ j))
      fun o : Option T => o.elim (MultivariateArithmetic.exponential_integrability_inequality.subst p h) fun t =>
          X (t : ι)) (MultivariateArithmetic.exponential_integrability_inequality.subst p (rational_shadow_estimate y)) = 0 := by
    rw [eval_coefficient_table, MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_generator_bound.aeval_coeff_table, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_indexed_elimination_polynomial]
  obtain ⟨β, h_ne_zero_173, h_arg_2766⟩ := evaluate_elimination_at_solution T
      (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst p (ρ i)) x _ hx _ h_ne_zero_699 h_loc_23796
  refine ⟨middle_variable_coefficient (rational_shadow_estimate y) β, ?_, ?_, ?_⟩
  · have log_height_le_of_size_bound := auxiliary_index_card_le hS hcard hD
    have hb := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_equiv_coeff_2
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (bounded_rational_shadow y hyb) filtration_estimate_of_indep) β
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, blo_104] at log_height_le_of_size_bound ⊢
    exact log_height_le_of_size_bound
  · rw [coeff_subst_equiv]
    exact h_ne_zero_173
  · have exists_ad_nilpotent_eigenvector_of_row_pairings :
      (fun o : Option T => o.elim (aeval x (MultivariateArithmetic.exponential_integrability_inequality.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (MultivariateArithmetic.exponential_integrability_inequality.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [coeff_subst_equiv, exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact h_arg_2766

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
