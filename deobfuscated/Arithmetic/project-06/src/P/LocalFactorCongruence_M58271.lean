module
public import P.AnalyticOrderProd_M78356
public import P.ExistsDifferentiableFactor_M89181

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : residue_ring_mod_nat p → Fin r → Fin r → prime_complex_subring p} {R : residue_ring_mod_nat p → ℍ → ℍ → ℂ}

private theorem exists_residue_operator_lift (S : Finset SL(2, ℤ)) (hS : ∀ g ∈ S, -g ∈ S) :
    ∃ H ⊆ S, 2 * H.card = S.card ∧ ∀ g ∈ H, -g ∉ H := by
  classical
  let P : SL(2, ℤ) → Prop := fun g => 0 < g.1 1 0 ∨ g.1 1 0 = 0 ∧ 0 < g.1 1 1
  have hP : ∀ g, P (-g) ↔ ¬ P g := by
    intro g
    have dif_105 := g.2
    rw [Matrix.det_fin_two] at dif_105
    have eva_108 : g.1 1 0 ≠ 0 ∨ g.1 1 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at dif_105
      simp at dif_105
    simp only [P, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    omega
  refine ⟨S.filter P, Finset.filter_subset _ _, ?_, fun g hg hng =>
    (hP g).mp (Finset.mem_filter.mp hng).2 (Finset.mem_filter.mp hg).2⟩
  have hcard : (S.filter fun g => ¬ P g).card = (S.filter P).card := by
    refine Finset.card_nbij' (fun g => -g) (fun g => -g) ?_ ?_ (fun g _ => neg_neg g)
      (fun g _ => neg_neg g)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, (hP g).mpr hg'.2⟩)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, fun h => (hP g).mp h hg'.2⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  omega

private theorem discriminant_fiber_formula (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hS : torsion_coordinate_polynomial_valuation_condition_1) (τ w : ℍ) :
    ∃ G : Finset SL(2, ℤ), (∀ g ∈ G, g • τ = w ∧ -g ∉ G) ∧
      G.card = if modular_discriminant w = modular_discriminant τ then analytic_prime_index τ else 0 := by
  classical
  split_ifs with hj
  swap
  · exact ⟨∅, by simp, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (blo_104.2 τ w).mp hj.symm
  have hcard : Nat.card {g : SL(2, ℤ) // g • τ = τ} = 2 * analytic_prime_index τ := hS τ
  have hfin : Finite {g : SL(2, ℤ) // g • τ = τ} := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard]
    unfold analytic_prime_index
    split_ifs <;> simp
  have h_loc_13710 : {g : SL(2, ℤ) | g • τ = τ}.Finite := hfin
  obtain ⟨H, h_mem_412, hH, hneg⟩ := exists_residue_operator_lift h_loc_13710.toFinset fun g hg => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg ⊢
    rwa [ModularGroup.SL_neg_smul]
  have h_loc_11165 : h_loc_13710.toFinset.card = 2 * analytic_prime_index τ := by
    rw [← hcard, ← Set.ncard_eq_toFinset_card _ h_loc_13710]
    rfl
  refine ⟨H.image (g₀ * ·), ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨?_, fun hc => ?_⟩
    · have : u • τ = τ := by simpa using h_mem_412 hu
      rw [mul_smul, this, hg₀]
    · obtain ⟨v, wed_100, hvu⟩ := Finset.mem_image.mp hc
      rw [← mul_neg, mul_right_inj] at hvu
      exact hneg u hu (hvu ▸ wed_100)
  · rw [Finset.card_image_of_injective _ (mul_right_injective g₀)]
    omega

private def matrix_of_triple (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.2.2 : ℤ), -x.2.1; 0, x.1]

private theorem prescribed_local_factors_mul_2 {τ₁ τ₂ : ℍ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    {g : SL(2, ℤ)} (hg : g • τ₁ = ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) :
    PrescribedLocalFactors (matrix_of_triple x * g.1) τ₁ τ₂ := by
  have has_fderiv_at_im_of_has_deriv_at : 0 < ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2).im := by
    have := τ₂.im_pos
    suffices 0 < (x.1 : ℝ) * τ₂.im / x.2.2 by simpa [Complex.div_natCast_im]
    positivity
  have hw := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at, coe_specialLinearGroup_apply, algebraMap_int_eq,
    eq_intCast, Complex.ofReal_intCast] at hw
  have hden : (g.1 1 0 : ℂ) * τ₁ + g.1 1 1 ≠ 0 := by
    intro h0
    rw [← hw, h0, div_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
    exact lt_irrefl _ has_fderiv_at_im_of_has_deriv_at
  have hd' : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_eq_div_iff hden hd'] at hw
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, g.2, matrix_of_triple, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    positivity
  · suffices (((x.2.2 : ℂ) * g.1 0 0 - x.2.1 * g.1 1 0) * τ₁ + (x.2.2 * g.1 0 1 - x.2.1 * g.1 1 1) =
        (x.1 * g.1 1 0 * τ₁ + x.1 * g.1 1 1) * τ₂) by
      simpa [matrix_of_triple, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    linear_combination hw

private theorem matrix_of_triple_factor_unique {x x' : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hb : x.2.1 < x.2.2)
    (hb' : x'.2.1 < x'.2.2) {g g' : SL(2, ℤ)} (h : matrix_of_triple x * g.1 = matrix_of_triple x' * g'.1) :
    x = x' ∧ g = g' := by
  have hu : matrix_of_triple x * (g * g'⁻¹).1 = matrix_of_triple x' := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_one]
  rw [← mul_inv_eq_one (a := g)]
  generalize g * g'⁻¹ = u at hu
  have symplectic_entry_eq_dot_product : x.2.2 * u.1 0 0 + -(x.2.1 * u.1 1 0) = x'.2.2 := by
    simpa [matrix_of_triple, Matrix.mul_apply] using congrFun (congrFun hu 0) 0
  have h_loc_17818 : x.2.2 * u.1 0 1 + -(x.2.1 * u.1 1 1) = -x'.2.1 := by
    simpa [matrix_of_triple, Matrix.mul_apply] using congrFun (congrFun hu 0) 1
  have frame_sub_ne_zero : u.1 1 0 = 0 := by
    simpa [matrix_of_triple, Matrix.mul_apply, ha.ne'] using congrFun (congrFun hu 1) 0
  have h_loc_8636 : x.1 * u.1 1 1 = x'.1 := by
    simpa [matrix_of_triple, Matrix.mul_apply] using congrFun (congrFun hu 1) 1
  have dif_105 := u.2
  rw [Matrix.det_fin_two, frame_sub_ne_zero, mul_zero, sub_zero] at dif_105
  have ha' : (0 : ℤ) < x.1 := by exact_mod_cast ha
  have h_loc_1598 : u.1 1 1 = 1 := by
    have h0 : (0 : ℤ) ≤ x'.1 := by positivity
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' dif_105 with h1 | h1
    · exact h1.2
    · rw [h1.2] at h_loc_8636
      omega
  rw [h_loc_1598, mul_one] at dif_105 h_loc_8636 h_loc_17818
  rw [dif_105, frame_sub_ne_zero] at symplectic_entry_eq_dot_product
  have h_loc_3347 : u.1 0 1 = 0 := by
    have h1 : (x.2.1 : ℤ) < x.2.2 := by exact_mod_cast hb
    have h2 : (x'.2.1 : ℤ) < x'.2.2 := by exact_mod_cast hb'
    have h3 : (0 : ℤ) ≤ x.2.1 := by positivity
    have h4 : (0 : ℤ) ≤ x'.2.1 := by positivity
    rcases lt_trichotomy (u.1 0 1) 0 with hn | hz | hpos
    · nlinarith
    · exact hz
    · nlinarith
  rw [h_loc_3347] at h_loc_17818
  refine ⟨Prod.ext (by omega) (Prod.ext (by omega) (by omega)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_loc_1598, h_loc_3347, frame_sub_ne_zero, dif_105]

private theorem coefficient_product_invariant (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.det = t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    polynomial_coefficient_product c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = polynomial_coefficient_product c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at h1
  have is_unit_of_matrix_base_change : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold polynomial_coefficient_product
  rw [Matrix.det_mul, g.2, mul_one, is_unit_of_matrix_base_change]
  exact if_congr hiff rfl h1

private theorem coefficient_product_eq_residue_weight (H : modular_expansion_condition_1 t N₀ m₀ c F) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t), polynomial_coefficient_product c ψ (matrix_of_triple x * g.1) =
      matrix_residue_weight_1 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrix_of_triple x := by
    simp [matrix_of_triple, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold matrix_residue_weight_1
  rw [hadj]
  symm
  refine Finset.sum_nbij' (fun ψ => ψ * u.1) (fun ψ => ψ * (u⁻¹).1) ?_ ?_ ?_ ?_ ?_
  · intro ψ hψ
    simpa [Matrix.det_mul, u.2] using hψ
  · intro ψ hψ
    simpa [Matrix.det_mul, (u⁻¹).2, -Matrix.SpecialLinearGroup.coe_inv] using hψ
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ hψ
    exact (coefficient_product_invariant H (Finset.mem_filter.mp hψ).2 _ g).symm

private theorem coefficient_product_support (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.det = t)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : 0 < X.det) :
    0 ≤ polynomial_coefficient_product c ψ X ∧ (¬ ideal_relation_condition ψ X → polynomial_coefficient_product c ψ X = 0) := by
  obtain ⟨-, -, -, hei_109, -, -, hw, -⟩ := H.2.2 ψ hψ
  unfold polynomial_coefficient_product
  split_ifs
  · simp
  rcases lt_or_ge (m₀ : ℤ) X.det with hm | hm
  · simp [hei_109 _ _ (neg_lt_neg hm)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have dif_105 : ((k : ℕ) : ZMod p) = (X.map ((↑) : ℤ → ZMod p)).det := by
    have := (Int.castRingHom (ZMod p)).map_det X
    rw [hk] at this
    simpa using this
  obtain ⟨h1, h2⟩ := hw k _ (by omega) (by omega) dif_105
  rw [hk]
  have h0 : 0 ≤ matrix_residue_weight ψ (X.map ((↑) : ℤ → ZMod p)) k := by
    unfold matrix_residue_weight
    positivity
  have hc : 0 ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := by
    have : (0 : ℝ) ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := le_trans (by positivity) h1
    exact_mod_cast this
  refine ⟨hc, fun hM => le_antisymm ?_ hc⟩
  rw [ideal_relation_condition, not_or] at hM
  have hM1 : ¬ zmod_two_by_two_matrix_pairing (X.map ((↑) : ℤ → ZMod p)) ψ = 0 := hM.1
  rw [matrix_residue_weight_2, ite_eq_right hM1, ite_eq_right hM.2, add_zero, mul_zero] at h2
  exact_mod_cast h2

private theorem matrix_residue_sum_formula (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hS : torsion_coordinate_polynomial_valuation_condition_1) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, PrescribedLocalFactors X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ triple_indices k,
        (24 * matrix_residue_weight_1 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if modular_discriminant (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modular_discriminant τ₁ then analytic_prime_index τ₁ else 0) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t),
        (24 * ∑ X ∈ s, polynomial_coefficient_product c ψ X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    discriminant_fiber_formula blo_104 hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (triple_indices k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrix_of_triple i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, triple_indices, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_loc_3012 : ∀ i ∈ I, PrescribedLocalFactors (f i) τ₁ τ₂ := fun i hi =>
    prescribed_local_factors_mul_2 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := matrix_of_triple_factor_unique ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_loc_3012 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrix_of_triple x' * g'.1 = matrix_of_triple x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := matrix_of_triple_factor_unique ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : residue_ring_mod_nat p, ψ.det = t → ∀ i ∈ I, 0 ≤ polynomial_coefficient_product c ψ (f i) := fun ψ hψ i hi =>
    (coefficient_product_support H hψ (h_loc_3012 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t),
      ((24 * ∑ X ∈ I.image f, polynomial_coefficient_product c ψ X).toNat : ℤ) =
        ∑ i ∈ I, 24 * polynomial_coefficient_product c ψ (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (Finset.mem_filter.mp hψ).2))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h_loc_5629 : ∀ g ∈ G x, ∑ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t),
      24 * polynomial_coefficient_product c ψ (f ⟨k, x, g⟩) =
        ((24 * matrix_residue_weight_1 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← coefficient_product_eq_residue_weight H x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (Finset.mem_filter.mp hψ).2 _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem PrimeKernelExpansionData.local_factor_congruence (hF : matrix_fourier_inversion_and_hyperplane_sum) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7) (hS : torsion_coordinate_polynomial_valuation_condition_1)
    (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) (ψ : residue_ring_mod_nat p) (τ₁ τ₂ : ℍ) (hψ : ψ.det = t)
    (hX : ∀ X, PrescribedLocalFactors X τ₁ τ₂ → ideal_relation_condition ψ X → ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) :
    R ψ τ₁ τ₂ ≠ 0 := by
  obtain ⟨s, hs, hsum⟩ := matrix_residue_sum_formula blo_104 hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have height_bound_prod := analytic_order_prod (Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.kernel_analytic_at_right (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq blo_104 H ht τ₁] at height_bound_prod
  rw [discriminant_difference_product hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at height_bound_prod
  have hle := term_le_of_sum_le _ _ (fun ψ => (24 * ∑ X ∈ s, polynomial_coefficient_product c ψ X).toNat)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩)
    (fun ψ' hψ' => h.coefficient_sum_local_factors hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs)
    height_bound_prod.ge
  have house_zero_2 : ∑ X ∈ s, polynomial_coefficient_product c ψ X = 0 := by
    refine Finset.sum_eq_zero fun X hXs => ?_
    by_cases hM : ideal_relation_condition ψ X
    · exact ite_eq_left (hX X (hs X hXs).1 hM)
    · exact (coefficient_product_support H hψ (hs X hXs).1.1).2 hM
  simp only [house_zero_2, mul_zero, Int.toNat_zero, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  simpa using ((h.kernel_analytic_at_right hψ τ₁ τ₂).analyticOrderAt_eq_zero).mp hle

end Corollaries_1
