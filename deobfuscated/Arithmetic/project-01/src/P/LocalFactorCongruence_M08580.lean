import Mathlib
import P.IsCurveFunctionField_M20694

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem coeff_swap_coeff (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem coefficient_degree_le_iff {G : L[X][X]} {p : ℕ} : degree_of_var_sub_const_le_one G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold degree_of_var_sub_const_le_one
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [coeff_swap_coeff] using this
  · intro h N hN
    ext j
    simpa [coeff_swap_coeff] using h j N hN

theorem first_degree_swap (G : L[X][X]) : degree_of_var_sub_const_le_one (Bivariate.swap G) = bivariate_degree_1 G := by
  simp [degree_of_var_sub_const_le_one, bivariate_degree_1, Bivariate.swap_swap_apply]

theorem second_degree_swap (G : L[X][X]) : bivariate_degree_1 (Bivariate.swap G) = degree_of_var_sub_const_le_one G := by
  rfl

theorem swap_mem_box_iff {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, first_degree_swap, second_degree_swap]
  exact And.comm

theorem eval_eval_swap (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem mem_locus_swap_iff {G : L[X][X]} {z : L × L} :
    z ∈ affine_ratio_polynomial_locus (Bivariate.swap G) ↔ z.swap ∈ affine_ratio_polynomial_locus G := by
  simp only [affine_ratio_polynomial_locus, Set.mem_ofPred_eq, eval_eval_swap, Prod.fst_swap, Prod.snd_swap]

theorem swap_dvd_swap_iff {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem curve_function_field_swap_iff {m : ℕ} {characteristic_locus : L[X][X]} : IsCurveFunctionField m (Bivariate.swap characteristic_locus) ↔ IsCurveFunctionField m characteristic_locus := by
  unfold IsCurveFunctionField
  rw [first_degree_swap, second_degree_swap, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem IsCurveFunctionField.local_factor_congruence {m : ℕ} {characteristic_locus : L[X][X]} (h : IsCurveFunctionField m characteristic_locus) : characteristic_locus ≠ 0 := h.1.ne_zero

theorem first_degree_mul_le (G H : L[X][X]) : degree_of_var_sub_const_le_one (G * H) ≤ degree_of_var_sub_const_le_one G + degree_of_var_sub_const_le_one H := by
  unfold degree_of_var_sub_const_le_one
  rw [map_mul]
  exact natDegree_mul_le

theorem second_degree_mul_le (G H : L[X][X]) : bivariate_degree_1 (G * H) ≤ bivariate_degree_1 G + bivariate_degree_1 H := by
  exact natDegree_mul_le

theorem first_degree_mul {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : degree_of_var_sub_const_le_one (G * H) = degree_of_var_sub_const_le_one G + degree_of_var_sub_const_le_one H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold degree_of_var_sub_const_le_one
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem bivariate_degree_mul {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : bivariate_degree_1 (G * H) = bivariate_degree_1 G + bivariate_degree_1 H := by
  exact natDegree_mul hG hH

theorem tmul_mul_mem_box {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(first_degree_mul_le G H).trans (add_le_add hG.1 hH.1), (second_degree_mul_le G H).trans (add_le_add hG.2 hH.2)⟩

theorem box_mono_2 {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def bidegree_submodule (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [degree_of_var_sub_const_le_one], by simp [bivariate_degree_1]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem mem_bidegree_iff_box {p q : ℕ} {G : L[X][X]} : G ∈ bidegree_submodule p q ↔ G ∈ box p q := Iff.rfl

theorem coe_bidegree_submodule (p q : ℕ) :
    ((bidegree_submodule p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def bivariate_coeff (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem coeff_eq_zero_of_outside_box {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : bivariate_coeff G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((coefficient_degree_le_iff.mp hG.1 j).trans_lt h)
  · unfold bivariate_coeff
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem constant_mem_box {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [bivariate_degree_1]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem map_constant_mem_box_1 {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem nat_degree_le_of_mem_degree_lt {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem bivariate_ext {G H : L[X][X]} (h : ∀ i j, bivariate_coeff G i j = bivariate_coeff H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def bivariate_polynomial_of_finset (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ weighted_polynomial_degree ∈ s, monomial weighted_polynomial_degree.2 (monomial weighted_polynomial_degree.1 (f weighted_polynomial_degree))

theorem bivariate_coeff_monomial (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    bivariate_coeff (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨evr_100, blm_100⟩ := b
  unfold bivariate_coeff
  by_cases h2 : blm_100 = j <;> by_cases h1 : evr_100 = i <;> simp [coeff_monomial, h1, h2]

theorem coeff_bivariate_sum (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    bivariate_coeff (bivariate_polynomial_of_finset s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : bivariate_coeff (bivariate_polynomial_of_finset s f) i j = ∑ b ∈ s, bivariate_coeff (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold bivariate_coeff bivariate_polynomial_of_finset
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [bivariate_coeff_monomial]
  simp

theorem monomial_mem_box {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨coefficient_degree_le_iff.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem sum_monomials_mem_box {p q : ℕ} (f : ℕ × ℕ → L) :
    bivariate_polynomial_of_finset (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : bivariate_polynomial_of_finset (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ bidegree_submodule (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact monomial_mem_box (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem box_reconstruction_from_coefficients {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = bivariate_polynomial_of_finset (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun weighted_polynomial_degree => bivariate_coeff G weighted_polynomial_degree.1 weighted_polynomial_degree.2) := by
  apply bivariate_ext
  intro i j
  rw [coeff_bivariate_sum]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply coeff_eq_zero_of_outside_box hG
    omega

noncomputable def bidegree_box (p q : ℕ) : bidegree_submodule (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun weighted_polynomial_degree => bivariate_coeff (G : L[X][X]) weighted_polynomial_degree.1 weighted_polynomial_degree.2
  map_add' := by
    intro G H
    funext weighted_polynomial_degree
    simp [bivariate_coeff]
  map_smul' := by
    intro c G
    funext weighted_polynomial_degree
    simp [bivariate_coeff]

theorem box_coordinates_bijective (p q : ℕ) : Function.Bijective (bidegree_box (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply bivariate_ext
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [coeff_eq_zero_of_outside_box G.2                h', coeff_eq_zero_of_outside_box H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun weighted_polynomial_degree =>
      if h : weighted_polynomial_degree.1 < p + 1 ∧ weighted_polynomial_degree.2 < q + 1 then f (⟨weighted_polynomial_degree.1, h.1⟩, ⟨weighted_polynomial_degree.2, h.2⟩) else 0
    refine ⟨⟨bivariate_polynomial_of_finset (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, sum_monomials_mem_box F⟩, ?_⟩
    funext weighted_polynomial_degree
    have := coeff_bivariate_sum (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F weighted_polynomial_degree.1 weighted_polynomial_degree.2
    simp only [bidegree_box, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (weighted_polynomial_degree.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp weighted_polynomial_degree.1.2
    have h2 : (weighted_polynomial_degree.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp weighted_polynomial_degree.2.2
    simp [F, h1, h2]

noncomputable def quotient_basis_equiv (p q : ℕ) : bidegree_submodule (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (bidegree_box p q) (box_coordinates_bijective p q)

instance finite_dimensional_bidegree_submodule (p q : ℕ) :
    FiniteDimensional L (bidegree_submodule (L := L) p q) :=
  LinearEquiv.finiteDimensional (quotient_basis_equiv p q).symm

end C

theorem uniformized_torsion_subgroup (p q : ℕ) : Module.finrank L (C.bidegree_submodule (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.quotient_basis_equiv p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem span_products_eq_box {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun weighted_polynomial_degree : ι × ι' => C (g weighted_polynomial_degree.1) * (g' weighted_polynomial_degree.2).map C) =
      bidegree_submodule p q := by
  let B : L[X] →ₗ[L] L[X] →ₗ[L] L[X][X] := LinearMap.mk₂ L (fun u v => C u * v.map C)
    (by intros; simp [add_mul])
    (by intro c u v; rw [← Polynomial.smul_C, smul_mul_assoc])
    (by intros; rw [Polynomial.map_add, mul_add])
    (by
      intro c u v
      rw [← mul_smul_comm]
      congr 1
      ext n : 1
      simp [coeff_map, coeff_smul, Polynomial.smul_C])
  have hS : Submodule.span L (Set.range fun weighted_polynomial_degree : ι × ι' => C (g weighted_polynomial_degree.1) * (g' weighted_polynomial_degree.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v wed_100
    have := tmul_mul_mem_box (constant_mem_box (nat_degree_le_of_mem_degree_lt hu))
      (map_constant_mem_box_1 (nat_degree_le_of_mem_degree_lt wed_100))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [box_reconstruction_from_coefficients hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (bivariate_coeff G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem eval_map_eval_eq_eval_eval (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem lar_100 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs distinguished_filtration : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ distinguished_filtration.card)
    (h : ∀ x ∈ xs, ∀ y ∈ distinguished_filtration, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ distinguished_filtration
    · intro y hy
      rw [eval_map_eval_eq_eval_eval]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (coefficient_degree_le_iff.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem characteristic_locus_eval_ne_zero {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) (x : L) :
    characteristic_locus.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ characteristic_locus := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (characteristic_locus.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases h_mem_495.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := h_mem_495.2.2.2.1
    have : bivariate_degree_1 characteristic_locus = 0 := by
      unfold bivariate_degree_1
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem prime_matrix_vector_criterion {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) (x : L) (distinguished_filtration : Finset L)
    (h : ∀ y ∈ distinguished_filtration, (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus) : distinguished_filtration.card ≤ bivariate_degree_1 characteristic_locus := by
  have hP := characteristic_locus_eval_ne_zero h_mem_495 x
  have hsub : distinguished_filtration.val ⊆ (characteristic_locus.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, eval_map_eval_eq_eval_eval]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem card_le_characteristic_degree {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus) : xs.card ≤ degree_of_var_sub_const_le_one characteristic_locus := by
  have := prime_matrix_vector_criterion (curve_function_field_swap_iff.mpr h_mem_495) y xs (fun x hx => by
    rw [mem_locus_swap_iff]
    exact h x hx)
  rwa [second_degree_swap] at this

theorem finite_integral_extensions_of_map {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) (x : L) :
    {y : L | (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus}.Finite := by
  classical
  apply ((characteristic_locus.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (characteristic_locus_eval_ne_zero h_mem_495 x), IsRoot.def, eval_map_eval_eq_eval_eval]
  exact hy

theorem exists_box_quotient_of_divisibility {characteristic_locus G : L[X][X]} (h_mem_495 : characteristic_locus ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : characteristic_locus ∣ G) : ∃ R ∈ box (p - degree_of_var_sub_const_le_one characteristic_locus) (q - bivariate_degree_1 characteristic_locus), G = characteristic_locus * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [degree_of_var_sub_const_le_one], by simp [bivariate_degree_1]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [first_degree_mul h_mem_495 hR] at this
      show degree_of_var_sub_const_le_one R ≤ p - degree_of_var_sub_const_le_one characteristic_locus
      omega
    · have := hG.2
      rw [bivariate_degree_mul h_mem_495 hR] at this
      show bivariate_degree_1 R ≤ q - bivariate_degree_1 characteristic_locus
      omega

end C

end NumberFieldPolynomials_1
