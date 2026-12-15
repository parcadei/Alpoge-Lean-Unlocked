module
public import P.BinaryFormEqZeroOfEval_M70360
public import P.EvalSmulOfHomogeneousTernary_M00491

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

namespace dedekind_specialization_of_binary_form_vanishing

variable {F : Type} [Field F] {δ : ℕ}

def binary_exponent_2 (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem binary_exponent_apply_zero (i : Fin (δ + 1)) : binary_exponent_2 δ i 0 = i := by simp [binary_exponent_2]

theorem binary_exponent_snd (i : Fin (δ + 1)) : binary_exponent_2 δ i 1 = δ - i := by simp [binary_exponent_2]

theorem binary_exponent_injective : Function.Injective (binary_exponent_2 δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [binary_exponent_apply_zero] at h0
  exact Fin.ext h0

theorem exists_binary_exponent_index {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, binary_exponent_2 δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [binary_exponent_2]; omega

def binary_form_of_coeffs (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (binary_exponent_2 δ i) (c i)

theorem coeff_binary_form (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (binary_form_of_coeffs c).coeff (binary_exponent_2 δ i) = c i := by
  simp [binary_form_of_coeffs, coeff_monomial, binary_exponent_injective.eq_iff]

theorem binary_form_homogeneous (c : Fin (δ + 1) → F) : (binary_form_of_coeffs c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [binary_exponent_2, map_add, Finsupp.degree_single]
  omega

theorem eval_binary_form_at_one (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (binary_form_of_coeffs c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [binary_form_of_coeffs, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, binary_exponent_apply_zero,
    binary_exponent_snd]
  simp

theorem homogeneous_eq_binary_form {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = binary_form_of_coeffs fun i => p.coeff (binary_exponent_2 δ i) := by
  ext m
  by_cases h : ∃ i, binary_exponent_2 δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_binary_form]
  · have h1 : p.coeff m = 0 := by
      by_contra eva_108
      exact h (exists_binary_exponent_index hp eva_108)
    have h2 : (binary_form_of_coeffs fun i => p.coeff (binary_exponent_2 δ i)).coeff m = 0 := by
      by_contra eva_108
      exact h (exists_binary_exponent_index (binary_form_homogeneous _) eva_108)
    rw [h1, h2]

theorem det_zero_transitive {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : derivation_expansion_comparison a w = 0)
    (hy : derivation_expansion_comparison y w = 0) : derivation_expansion_comparison a y = 0 := by
  have key : ∀ j, derivation_expansion_comparison a y * w j = 0 := by
    intro j
    simp only [derivation_expansion_comparison] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem projective_condition_smul (f : HomogeneousBinaryMap F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.projective_iterates_proportional y) : f.projective_iterates_proportional (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [HomogeneousBinaryMap.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
    ring
  have h_loc_11490 : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [h_loc_11490, h_loc_11490]
  simp only [derivation_expansion_comparison, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem exists_subfield_representative (E : Subfield F) (f : HomogeneousBinaryMap F δ) (hE : ∀ t : F, f.projective_iterates_proportional ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.projective_iterates_proportional y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ derivation_expansion_comparison y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [derivation_expansion_comparison, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact projective_condition_smul f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [derivation_expansion_comparison]
      simp
      field_simp
      ring

def augmented_coordinate_array {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem map_augmented_coordinate_array {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (augmented_coordinate_array s w p) = augmented_coordinate_array (φ s) (fun j => φ (w j)) p := by
  simp [augmented_coordinate_array, apply_ite φ]

theorem binary_form_evaluation_determinant (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, augmented_coordinate_array s w p * u p = derivation_expansion_comparison (fun e => eval ![s, 1] (binary_form_of_coeffs fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [derivation_expansion_comparison, eval_binary_form_at_one, augmented_coordinate_array, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem exists_injection_of_le_encard {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, hme_102⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hme_102
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hme_102] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end dedekind_specialization_of_binary_form_vanishing

open dedekind_specialization_of_binary_form_vanishing in
theorem ring_of_integers_condition_holds : dedekind_specialization_of_binary_form_vanishing := by
  intro h_arg_8170 h_le_8207 h_arg_7715 h_le_822 h_le_3709 F _ E δ f hE h_loc_18314
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.projective_iterates_proportional ![t, 1]}.encard := by
    by_contra h
    exact h_loc_18314 (polynomial_field_condition_5 F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, h_arg_2574⟩ := exists_injection_of_le_encard hS
  have h_mem_58 : ∀ k, t k ∈ E := fun k => hE _ (h_arg_2574 k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : pair_family_condition x := by
    intro i j hij
    simp only [x, derivation_expansion_comparison]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => exists_subfield_representative E f hE (h_le_8207 F δ f _ (h_arg_2574 k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    augmented_coordinate_array (⟨t k, h_mem_58 k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (binary_exponent_2 δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        derivation_expansion_comparison (fun e => eval (x k) (binary_form_of_coeffs fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← binary_form_evaluation_determinant (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (augmented_coordinate_array (⟨t k, h_mem_58 k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [map_augmented_coordinate_array, Equiv.symm_apply_apply]
    rfl
  have h_loc_9298 : ∀ e, (binary_form_of_coeffs fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (homogeneous_eq_binary_form (f.homogeneous e)).symm
  have height_cons_one_le_sum : v ≠ 0 := by
    intro wed_100
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← h_loc_9298 e]
      simp [wed_100, binary_form_of_coeffs]
    exact h_arg_8170 F δ f ![1, 0] (by simp) (funext fun e => by simp [HomogeneousBinaryMap.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [h_loc_9298]
    exact hwy k
  have hme_100 : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => binary_form_of_coeffs fun i => u (idx (e, i))
    have h_loc_15097 : ∀ k, derivation_expansion_comparison (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine det_zero_transitive (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((binary_form_homogeneous _).mul (f.homogeneous 1)).sub
        ((binary_form_homogeneous _).mul (f.homogeneous 0))
    have hD0 := h_arg_7715 F (2 * δ) _ hD x hdist fun k => by
      simpa [derivation_expansion_comparison, HomogeneousBinaryMap.lift] using h_loc_15097 k
    obtain ⟨a, ha0, harnack_imaginary_part⟩ := h_le_822 F δ f (P 0) (P 1) (binary_form_homogeneous _) (binary_form_homogeneous _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact harnack_imaginary_part
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (binary_exponent_2 δ i) := (coeff_binary_form (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := h_le_3709 F E (2 * δ + 1) (2 * (δ + 1)) A v height_cons_one_le_sum hAv hme_100
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := exists_binary_exponent_index (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end w_arith.uniform_boundedness_of_preperiodic_points
