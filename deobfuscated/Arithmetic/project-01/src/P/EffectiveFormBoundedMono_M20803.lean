module
public import P.EffectiveFormBoundMono_M58928
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype
open scoped Nat Matrix

private theorem effective_form_bounded_mono_1 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_zero_2 {σ : Type} {g : ℕ} : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h

private theorem exists_int_mul_of_den_dvd {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem nsmul_mem_int_map_of_den_dvd {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := exists_int_mul_of_den_dvd (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem exists_common_denominator_mv_polynomial_1 {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, map_int_coefficients ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      nsmul_mem_int_map_of_den_dvd _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem integral_kernel_lifting {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (map_int_coefficients ℚ) *ᵥ x = 0 → ∃ z, B.map (map_int_coefficients ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (map_int_coefficients ℚ) *ᵥ (map_int_coefficients ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := exists_common_denominator_mv_polynomial_1 z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : map_int_coefficients ℚ ∘ z' = n • z := funext hz'
  change map_int_coefficients ℚ ((B *ᵥ z') i) = map_int_coefficients ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace ProjectiveImageCriterion
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ProjectiveImageCriterion g w) [Fintype ι] [DecidableEq ι]

theorem tangent_expansion_nsmul (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.exists_dual_tangent_expansion (fun β => n • a β) = n • M.exists_dual_tangent_expansion a := by
  simp only [exists_dual_tangent_expansion, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end ProjectiveImageCriterion

private theorem exists_zero_padded_family {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section FiltrationBreakpoints
variable {G : ℕ → ℕ} (h : Num_100 G) {i j b x y : ℕ}
include h

private theorem alg_of_size_add (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.lev_100 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem alg_of_size_mul_1 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.mat_101 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem pow_le_iterate_succ (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.pow_le_span_bounded_monomials (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end FiltrationBreakpoints

theorem interfield_integrality_1 : rank_one_root_relations_of_jet_growth := by
  intro G G' hL h_loc_3778 h_le_5382 E g ι _ w hw
  classical
  obtain ⟨h_arg_2650, h_loc_24266, -⟩ := h_loc_3778
  have hG := hL.1
  obtain ⟨M⟩ := h_le_5382 E g ι w hw
  have EtaleSolution : G g ≤ G^[1] g := le_rfl
  have MultiplicativeBifiltration : card ι ≤ G^[1] g := hw.2.1.trans (hG.weight_lt_of_boundary_bound g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; simp only [Function.iterate_one]; omega
  have height_linear_forms_le : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : three_parameter_matrix_size_bound (G g) (card ι) ≤ G^[30] g := by
    have tt := alg_of_size_add hG (alg_of_size_mul_1 hG A2 EtaleSolution) A1
    exact hG.up (alg_of_size_add hG (alg_of_size_add hG (alg_of_size_add hG EtaleSolution (alg_of_size_add hG (alg_of_size_add hG (alg_of_size_mul_1 hG
      (alg_of_size_mul_1 hG MultiplicativeBifiltration EtaleSolution) EtaleSolution) EtaleSolution) A1)) (alg_of_size_add hG (pow_le_iterate_succ hG (alg_of_size_add hG EtaleSolution A1) MultiplicativeBifiltration)
      (alg_of_size_add hG (alg_of_size_mul_1 hG (alg_of_size_mul_1 hG MultiplicativeBifiltration EtaleSolution) EtaleSolution) A1))) (alg_of_size_add hG EtaleSolution (alg_of_size_add hG
      (alg_of_size_mul_1 hG (alg_of_size_mul_1 hG MultiplicativeBifiltration EtaleSolution) tt) (alg_of_size_mul_1 hG MultiplicativeBifiltration (alg_of_size_mul_1 hG EtaleSolution (alg_of_size_add hG tt tt))))))
      (by norm_num)
  set g1 := three_parameter_matrix_size_bound (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.apply_le_iterate_succ hS
  have submodule_independence : G (G g1) ≤ G^[32] g := hG.apply_le_iterate_succ hB1
  obtain ⟨m, B, hBs, hAB, h_arg_5313⟩ := h_arg_2650 g1 (Fin M.dim) _ _ M.presentation_relation M.presentation_relation_field_condition
  have hT := h_loc_24266 (G g1) _ _ _ B hBs
  have exists_det_difference_representation := integral_kernel_lifting M.presentation_relation B (G (G g1))! (fun x hx => h_arg_5313 ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.presentation_relation *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let exists_finite_bihomogeneous_relations : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.integer_coordinate_polynomial fun j => M.exists_dual_tangent_expansion fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have h_loc_18314 : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact height_linear_forms_le (hG.up (alg_of_size_add hG MultiplicativeBifiltration (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf1⟩ := exists_zero_padded_family exists_finite_bihomogeneous_relations h_loc_18314
  have h_mem_1227 : ∀ a, exists_finite_bihomogeneous_relations a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases eq_zero_of_rat_mul_integral k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, bounded_zero_2⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.constraint_mem_witt_polynomials l, effective_form_bounded_mono_1 (height_linear_forms_le ?_) (M.bounded_presentation_generator l)⟩
        exact hG.up (alg_of_size_add hG (alg_of_size_add hG (alg_of_size_add hG EtaleSolution (alg_of_size_mul_1 hG EtaleSolution EtaleSolution))
          (alg_of_size_mul_1 hG EtaleSolution (alg_of_size_add hG EtaleSolution A1))) (alg_of_size_add hG EtaleSolution A1)) (by norm_num)
      · change M.exists_dual_tangent_expansion (fun β => B (.inl β) j) ∈ witt_constraint_polynomials w ∧
          Bounded_1 (G' g) (M.exists_dual_tangent_expansion fun β => B (.inl β) j)
        refine ⟨M.tangent_expansion_mem_witt_constraints (fun r => B r j) (hcol j), effective_form_bounded_mono_1 (height_linear_forms_le ?_)
          (M.bounded_tangent_expansion (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (alg_of_size_add hG (alg_of_size_add hG (alg_of_size_add hG hB1 (alg_of_size_mul_1 hG hB1 EtaleSolution))
          (alg_of_size_mul_1 hG MultiplicativeBifiltration (alg_of_size_mul_1 hG EtaleSolution (alg_of_size_add hG EtaleSolution A1)))) (pow_le_iterate_succ hG (alg_of_size_add hG EtaleSolution A1) MultiplicativeBifiltration))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.exists_lead_pow_reduction_mod_span F
    have blo_104 : Ideal.span (Set.range M.integer_coordinate_polynomial) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact h_mem_1227 (.inl l))
    have hJ' : Ideal.span (Set.range M.integer_coordinate_polynomial) ≤ witt_constraint_polynomials w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.constraint_mem_witt_polynomials l)
    have ha : M.exists_dual_tangent_expansion a ∈ witt_constraint_polynomials w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.exists_presentation_relation_lift a ha
    obtain ⟨e, z, hz⟩ := exists_det_difference_representation _ hs
    set N := (G (G g1))!
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (N ^ e) • M.exists_dual_tangent_expansion a ∈ Ideal.span (Set.range f) := by
      have h1 : M.exists_dual_tangent_expansion (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.exists_dual_tangent_expansion a := by
        rw [← M.tangent_expansion_nsmul]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.tangent_expansion_sum_mul]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_mem_1227 (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.exists_dual_tangent_expansion a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.exists_dual_tangent_expansion a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem parabolic_lie_automorphism_exp_of_nilpotent_ad ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (blo_104 hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (height_linear_forms_le (hG.up submodule_independence (by norm_num)))
    have hlead : M.lead ≤ G' g := height_linear_forms_le (hG.up (M.size.2.1.trans EtaleSolution) (by norm_num))
    obtain ⟨r2, rea_104⟩ := Nat.dvd_factorial M.one_pos_1 hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have decode_assignment : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← rea_104]
      rw [pow_add, decode_assignment, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end w_arith.number_field_absolute_value_condition_33
