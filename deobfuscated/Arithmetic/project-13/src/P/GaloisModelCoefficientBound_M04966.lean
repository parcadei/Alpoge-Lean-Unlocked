import P.EvalMonomialMemWeightFiltration_M27795
import P.WittEvaluationSubmoduleLaws_M84070

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104 triple_coordinate_term)
open w_arith.V.is_adapted_family.witt_discriminant_condition (witt_ghost_component witt_coordinate_eq_frobenius_pow witt_eval_specialize eval_witt_coordinate mem_binary_padic_weight_filtration_of_le)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
open w_arith.AllDegreesForm_1

private lemma auxiliary_degree_bounds_1 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have h_le_8507 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_lt_382 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have h_le_6587 : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, h_le_6587, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ h_lt_382
    _ = (g + 2) ^ 12 := by ring

private lemma inverse_factor_identity {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den h_loc_9946 residue_weighted_subobject level_operator_exponent : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (h_loc_1884 : den * h_loc_9946 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (local_valuation_transfer_of_variable_family : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : residue_weighted_subobject = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : level_operator_exponent = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = residue_weighted_subobject * (cof * x0 ^ A * h_loc_9946) + ∑ f, π f * (cof * x0 ^ A * h_loc_9946 * M * y f * n1 f ^ A * d * v f) ∧
      residue_weighted_subobject - U * level_operator_exponent =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have h_loc_16392 : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have h_loc_6046 : ∑ f, π f * (cof * x0 ^ A * h_loc_9946 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * h_loc_9946 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have h_loc_19987 : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h_loc_6046, h_loc_19987]
  simp only [mul_assoc] at hsy hsg local_valuation_transfer_of_variable_family hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * h_loc_9946))) * hP - cof * (x0 ^ A * (h_loc_9946 * M)) * hsy +
      q * (cof * (x0 ^ A * (h_loc_9946 * M))) * h2 + q * h_loc_9946 * (∏ f, v f) * local_valuation_transfer_of_variable_family -
      q * (∏ f, b f) * (∏ f, v f) * h_loc_1884 - q * h_loc_16392
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section integral_solution_of_inverse_matrices
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma component_mem_witt_evaluation_submodule (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y c w) :
    witt_ghost_component p n S w ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y c := by
  have h := SeparatingFormFamily.pow_mem_witt_evaluation_submodule_1 p (padic_matrix_set_transform p) n y (hw 0 hn) (p ^ (n - 1))
  rw [witt_coordinate_eq_frobenius_pow]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma zero_mem_witt_evaluation_submodule (w : WittVector p (padic_matrix_set_transform p)) :
    witt_ghost_component p n S (WittVector.map (algebraMap (padic_matrix_set_transform p) S) w) ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y 0 := by
  rw [witt_coordinate_eq_frobenius_pow, WittVector.map_coeff, ← map_pow]
  exact SeparatingFormFamily.algebra_map_mem_witt_evaluation p (padic_matrix_set_transform p) n y _

omit [Algebra (padic_matrix_set_transform p) S] in
private lemma eval_witt_ghost_substitution {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    witt_ghost_component p n S (eval_nested_mv_polynomial c z F) = eval₂ (Int.castRingHom S)
        (fun a => witt_ghost_component p n S (Sum.elim c z a)) F := by
  rw [eval_nested_mv_polynomial, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma mem_witt_evaluation_submodule {σ : Type} (v : σ → S) (wed_100 : ∀ a, v a ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (padic_matrix_set_transform p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine SeparatingFormFamily.aeval_mem_witt_submodule p (padic_matrix_set_transform p) n y v (fun _ => 1) wed_100 _ fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast exists_weighted_homogeneous_monic_relation

omit [CharP S p] in
private lemma coeff_pow_mem_witt_evaluation {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y c) :
    ∏ a ∈ s, f a ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SeparatingFormFamily.one_mem_witt_evaluation_zero p (padic_matrix_set_transform p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert SeparatingFormFamily.mul_mem_witt_evaluation_submodule p (padic_matrix_set_transform p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end integral_solution_of_inverse_matrices

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem galois_model_coefficient_bound (relative_integrality_2 : local_taylor_congruence.mv_polynomial_degree_condition_3) (𝒜 : Int_103 γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, CompatiblePolynomialPresentation (𝒜.exists_ring_model_of_galois_rat_func j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, Bounded_1 g (den j) ∧ Bounded_1 g (cof j) ∧ ∀ l, Bounded_1 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_ring p) (c : γ → witt_vector_ring p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
    (x : WittCoordinateLift p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S) (E : WittVector p S)
    (hE : witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) (specialize c' (∏ j, rename (exists_realization_with_prescribed_basis j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl)
      (specialize c' (rename (exists_realization_with_prescribed_basis l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (exists_realization_with_prescribed_basis j) (den j))))
    (t : ι → WittVector p S) (IntegralFieldExtensions_4 : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (h_le_1681 : eval_nested_mv_polynomial (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)) t 𝒜.D * IntegralFieldExtensions_4 = 1)
    (hDs : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (eval_nested_mv_polynomial (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)) t 𝒜.D))
    (h_le_42 : ∀ j f, ∃ v ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (eval_nested_mv_polynomial (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (h_arg_7920 : Submodule (padic_matrix_set_transform p) S)
    (hq : ∀ f, q ∈ Submodule.span (padic_matrix_set_transform p)
        {(IntegralFieldExtensions_4 * eval_nested_mv_polynomial (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n
          (fun i => IntegralFieldExtensions_4 * eval_nested_mv_polynomial (fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)) t (𝒜.z j f i))
              k ⊔ h_arg_7920) :
    ∃ P R : AnalyticCoordinateData (padic_matrix_set_transform p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ),
      P ∈ weight_filtration_1 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ weight_filtration_1 p _ _ 1 k' ∧
      R ∈ weight_filtration_1 p _ _ 1 k' ∧
      q ∈ Submodule.span (padic_matrix_set_transform p) {ev (padic_matrix_set_transform p) _ x P} * SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        h_arg_7920 * SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (padic_matrix_set_transform p) _ x (P - left_coordinate_data p (padic_matrix_set_transform p) n (.inr (j, .inr 0)) * R) ∈
        h_arg_7920 * SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have h_mem_621 : ∀ a, WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' (some a)) =
      WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' none) * WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)
  let h_loc_6829 : μ → IndependentTriple ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ),
      witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) (specialize c' (rename (exists_realization_with_prescribed_basis i) F)) = eval_nested_mv_polynomial cS (h_loc_6829 i) F := by
    intro i F
    rw [witt_eval_specialize]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have commuting_matrix_polynomial_relation : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have eval2_smul_of_is_homogeneous : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have height_bound_prod : (∏ i, eval_nested_mv_polynomial cS (h_loc_6829 i) (den i)) * E = 1 := by
    simpa only [commuting_matrix_polynomial_relation, map_prod, hspec] using hE
  set h_loc_9946 := E * ∏ i ∈ Finset.univ.erase j, eval_nested_mv_polynomial cS (h_loc_6829 i) (den i) with h_arg_4138
  have h_loc_1884 : eval_nested_mv_polynomial cS (h_loc_6829 j) (den j) * h_loc_9946 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => eval_nested_mv_polynomial cS (h_loc_6829 i) (den i))
      (Finset.mem_univ j)] at height_bound_prod
    linear_combination height_bound_prod
  have hw : ∀ l, x (.inr (j, l)) = h_loc_9946 * eval_nested_mv_polynomial cS (h_loc_6829 j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [eval2_smul_of_is_homogeneous, commuting_matrix_polynomial_relation, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (eval_nested_mv_polynomial cS (h_loc_6829 j) (den j)) := IsUnit.of_mul_eq_one _ h_loc_1884
  have h_loc_15074 : ∀ l, eval_nested_mv_polynomial cS (h_loc_6829 j) (den j) * x (.inr (j, l)) = eval_nested_mv_polynomial cS (h_loc_6829 j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination eval_nested_mv_polynomial cS (h_loc_6829 j) (num j l) * h_loc_1884
  obtain ⟨-, local_valuation_transfer_of_variable_family, h_loc_8005⟩ := (hP j (WittVector p S) cS (h_loc_6829 j)).2 cc t 0 h_mem_621 (fun l => hX l)
    (by simp [Int_103.exists_ring_model_of_galois_rat_func, eval_polynomial_mv_polynomial])
  obtain ⟨hz, hM⟩ := (h_loc_8005 hden (fun l => x (.inr (j, l)))).1 h_loc_15074
  simp only [Int_103.exists_ring_model_of_galois_rat_func, eval_polynomial_mv_polynomial, Polynomial.eval₂_C, pow_zero, mul_one] at local_valuation_transfer_of_variable_family hz hM
  have hR : ∀ f, ∃ configuration_set ∈ weight_filtration_1 p (fun _ : ζ => n) (padic_matrix_set_transform p) 1 k, ∃ h_arg_4792 ∈ h_arg_7920,
      q = witt_ghost_component p n S (IntegralFieldExtensions_4 * eval_nested_mv_polynomial cc t (𝒜.β j f)) *
        ev (padic_matrix_set_transform p) _ (fun i => IntegralFieldExtensions_4 * eval_nested_mv_polynomial cc t (𝒜.z j f i)) configuration_set + h_arg_4792 := by
    intro f
    obtain ⟨a, ha, h_arg_4792, h_loc_3000, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨configuration_set, h_loc_22674, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨configuration_set, h_loc_22674, h_arg_4792, h_loc_3000, rfl⟩
  choose R h_loc_23653 π hπ h_monic_15 using hR
  obtain ⟨P, Q, h_loc_6642, hP1, h_loc_3705, com_102⟩ := polynomial_jet_degree_estimate relative_integrality_2 p n k hn j R h_loc_23653 τ (s j) (s' j) (hτ j)
  have int_109 : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (IntegralFieldExtensions_4 * eval_nested_mv_polynomial cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : eval_nested_mv_polynomial cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * eval_nested_mv_polynomial cc t (𝒜.z j f i) := hz f b i
    linear_combination IntegralFieldExtensions_4 * h1 - x (.inr (j, some (f, b, i))) * h_le_1681
  obtain ⟨coordinate_pair_polynomial_1, h_loc_18550⟩ := com_102 S x (fun f i => IntegralFieldExtensions_4 * eval_nested_mv_polynomial cc t (𝒜.z j f i)) int_109
  choose v wed_100 hvb using h_le_42 j
  have h_ne_zero_1195 : ∀ w : WittVector p S, witt_component_value p n w = witt_ghost_component p n S w := fun _ => rfl
  simp only [h_ne_zero_1195] at coordinate_pair_polynomial_1 h_loc_18550
  have h_loc_7666 := congrArg (witt_ghost_component p n S) local_valuation_transfer_of_variable_family
  have hM' := congrArg (witt_ghost_component p n S) hM
  simp only [triple_coordinate_term, map_mul, map_pow, map_prod, map_sum, map_add] at h_loc_7666 hM'
  simp only [IndependentTriple.exists_denominator_of_polynomial_relation, ite_true, ite_false, Bool.false_eq_true] at h_loc_7666 hM'
  have hde : witt_ghost_component p n S (eval_nested_mv_polynomial cc t 𝒜.D) * witt_ghost_component p n S IntegralFieldExtensions_4 = 1 := by rw [← map_mul, h_le_1681, map_one]
  have h_loc_24761 : witt_ghost_component p n S (eval_nested_mv_polynomial cS (h_loc_6829 j) (den j)) * witt_ghost_component p n S h_loc_9946 = 1 := by
    rw [← map_mul, h_loc_1884, map_one]
  obtain ⟨exists_root_action_scalar, grading_compatibility_of_conjugation⟩ := inverse_factor_identity (A := n * k) (q := q) (d := witt_ghost_component p n S (eval_nested_mv_polynomial cc t 𝒜.D))
    (e := witt_ghost_component p n S IntegralFieldExtensions_4) (M := witt_ghost_component p n S (x (.inl (.inr (j, .inr 1)))))
    (U := witt_ghost_component p n S (x (.inl (.inr (j, .inr 0))))) (mu := witt_ghost_component p n S (x (.inr (j, none))))
    (cof := witt_ghost_component p n S (eval_nested_mv_polynomial cS (h_loc_6829 j) (cof j))) (x0 := witt_ghost_component p n S (x (.inl (.inl none))))
    (den := witt_ghost_component p n S (eval_nested_mv_polynomial cS (h_loc_6829 j) (den j))) (h_loc_9946 := witt_ghost_component p n S h_loc_9946)
    (residue_weighted_subobject := ev (padic_matrix_set_transform p) _ x P) (level_operator_exponent := ev (padic_matrix_set_transform p) _ x Q)
    (y := fun f => witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => witt_ghost_component p n S (eval_nested_mv_polynomial cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (padic_matrix_set_transform p) _ (fun i => IntegralFieldExtensions_4 * eval_nested_mv_polynomial cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb h_loc_24761 (fun f => by rw [h_monic_15 f, map_mul]) h_loc_7666 hM' coordinate_pair_polynomial_1 h_loc_18550
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, witt_ghost_component p n S (x (.inl l)) ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y 1 := fun l =>
    component_mem_witt_evaluation_submodule y hn (SeparatingFormFamily.bounded_adjoin_generator_2 p (padic_matrix_set_transform p) n y (some l))
  have h_loc_2252 : witt_ghost_component p n S E ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y 1 :=
    component_mem_witt_evaluation_submodule y hn (SeparatingFormFamily.bounded_adjoin_generator_2 p (padic_matrix_set_transform p) n y none)
  have exists_mvpolynomial_of_bivariate : ∀ i (F : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ), F.totalDegree ≤ g →
      witt_ghost_component p n S (eval_nested_mv_polynomial cS (h_loc_6829 i) F) ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y g := by
    intro i F hF
    rw [eval_witt_ghost_substitution]
    refine mem_witt_evaluation_submodule y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact SeparatingFormFamily.witt_evaluation_submodule_mono p (padic_matrix_set_transform p) n y zero_le_one (zero_mem_witt_evaluation_submodule y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have h_mem_1015 : witt_ghost_component p n S h_loc_9946 ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (1 + card μ * g) := by
    rw [h_arg_4138, map_mul, map_prod]
    refine SeparatingFormFamily.witt_evaluation_submodule_mono p (padic_matrix_set_transform p) n y ?_ (SeparatingFormFamily.mul_mem_witt_evaluation_submodule p (padic_matrix_set_transform p) n y h_loc_2252
      (coeff_pow_mem_witt_evaluation y _ _ fun i _ => exists_mvpolynomial_of_bivariate i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, polynomial_relation_iff, h12, h_le_6587, valuation_condition_of_analytic_hypotheses⟩ := 
    auxiliary_degree_bounds_1 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have h_loc_7470 : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have h_loc_1809 : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast polynomial_relation_iff
  have prime_condition_of_height_bounds : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have h_loc_12291 : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_le_6587
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast valuation_condition_of_analytic_hypotheses
  have h_loc_15562 : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := SeparatingFormFamily.witt_evaluation_submodule_mono p (padic_matrix_set_transform p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y a)
    (hw : w ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y b) => SeparatingFormFamily.mul_mem_witt_evaluation_submodule p (padic_matrix_set_transform p) n y hu hw
  have ten_101 := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    SeparatingFormFamily.pow_mem_witt_evaluation_submodule_1 p (padic_matrix_set_transform p) n y (hgen l) (n * k)
  have hd : witt_ghost_component p n S (eval_nested_mv_polynomial cc t 𝒜.D) ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y ((g + 2) ^ 8 : ℕ) :=
    component_mem_witt_evaluation_submodule y hn hDs
  have ho : witt_ghost_component p n S (eval_nested_mv_polynomial cS (h_loc_6829 j) (cof j)) * witt_ghost_component p n S
      (x (.inl (.inl none))) ^ (n * k) *
      witt_ghost_component p n S h_loc_9946 ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (exists_mvpolynomial_of_bivariate j _ (hb j).2.1.1) (ten_101 _)) h_mem_1015)
  have h_loc_24055 : witt_ghost_component p n S (x (.inr (j, none))) ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul h_mem_1015 (exists_mvpolynomial_of_bivariate j _ ((hb j).2.2 none).1))
  have h_loc_18716 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), witt_ghost_component p n S (x (.inl a)) *
      witt_ghost_component p n S (x (.inl b)) * witt_ghost_component p n S (x (.inl c)) ^ (n * k) ∈
        SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (ten_101 c))
  have hxb : ev (padic_matrix_set_transform p) _ x (left_coordinate_data p (padic_matrix_set_transform p) n (.inr (j, .inr 0))) =
      witt_ghost_component p n S (x (.inl (.inr (j, .inr 0)))) :=
    eval_witt_coordinate hn x _
  refine ⟨P, Q, h_loc_6642, mem_binary_padic_weight_filtration_of_le hP1 rk, mem_binary_padic_weight_filtration_of_le h_loc_3705 rk, ?_, ?_⟩
  · rw [exists_root_action_scalar]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono h_loc_12291 ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (h_loc_18716 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (wed_100 f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, grading_compatibility_of_conjugation]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := h_loc_18716 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := h_loc_18716 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) h_loc_24055) (hgen (.inr (j, .inl (f, 2)))))
      (ten_101 (.inr (j, .inl (f, 1))))
    have h5 : witt_ghost_component p n S (x (.inl (.inr (j, .inr 1)))) * witt_ghost_component p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        witt_ghost_component p n S (x (.inl (.inr (j, .inr 0)))) * witt_ghost_component p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        witt_ghost_component p n S (x (.inl (.inr (j, .inr 0)))) * witt_ghost_component p n S (x (.inr (j, none))) *
          witt_ghost_component p n S (x (.inl (.inr (j, .inl (f, 2))))) * witt_ghost_component p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (wed_100 f)) h5)

end w_arith.FixedDegree_1
