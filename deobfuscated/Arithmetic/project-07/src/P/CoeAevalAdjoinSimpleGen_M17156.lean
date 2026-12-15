module
public import P.BoundedDegreeValues_M35595
public import P.ConstantLeIterate_M23382
import P.HeightMulLe_M99787

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel
open Corollaries_1.Curves_1.NumberFieldTower_3

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def polynomial_evaluation_matrix (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    elimination_polynomial P (A l * A b)

private theorem coe_aeval_adjoin_simple_gen (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem aeval_mul_eq_gen_smul_1 (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, coe_aeval_adjoin_simple_gen]

private theorem trace_eq_table_eval (𝓑 : Med_100 F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, aeval_mul_eq_gen_smul_1, map_smul, 𝓑.trace_dual_basis_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem basis_fraction_presentation (𝓑 : Med_100 F K) {P : F[X][X]} {y : K}
    (hM : IntegralProjectiveFamily P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (polynomial_evaluation_matrix P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (polynomial_evaluation_matrix P A B).det * 𝓑.dual a =
      (∑ b, C ((polynomial_evaluation_matrix P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have h_ne_zero_1056 : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have trace_bound_of_entry_bounds : ∀ l b, aeval 𝓑.t (elimination_polynomial P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← norm_eq_eval_eliminant hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, aeval_mul_eq_gen_smul_1, map_smul, smul_eq_mul, IntermediateField.coe_mul, coe_aeval_adjoin_simple_gen]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (polynomial_evaluation_matrix P A B) with h_arg_5284
  have h_le_2281 : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [h_arg_5284, RingHom.mapMatrix_apply, Matrix.map_apply, polynomial_evaluation_matrix, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, trace_bound_of_entry_bounds, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have h_loc_16134 : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have h_loc_10337 : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [h_le_2281, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [h_loc_16134 a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.trace_dual_basis_mul]
    split_ifs <;> simp
  have dif_105 : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, h_loc_10337, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at dif_105; exact pow_ne_zero _ h_ne_zero_1056 dif_105.symm
  have h_loc_22966 : aeval 𝓑.t (polynomial_evaluation_matrix P A B).det = M.det := by
    rw [h_arg_5284, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← h_loc_22966, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [h_loc_10337, Matrix.mul_smul, Matrix.mul_one]
  have h_loc_8137 : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have h_loc_6220 : ∀ b, aeval 𝓑.t ((polynomial_evaluation_matrix P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [h_arg_5284, ← RingHom.map_adjugate]; rfl
  rw [h_loc_22966, h_loc_16134 a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, h_loc_8137 b, h_loc_6220, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem specialization_of_polynomial_relations (𝓑 : Med_100 F K) {P : F[X][X]} {y : K} (hM : IntegralProjectiveFamily P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = elimination_polynomial P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← norm_eq_eval_eliminant hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, aeval_mul_eq_gen_smul_1, map_smul, trace_eq_table_eval, smul_eq_mul, IntermediateField.coe_mul,
    coe_aeval_adjoin_simple_gen, coe_aeval_adjoin_simple_gen, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem exists_height_bounded_representation (hG : Num_100 G) (hH : 0 ≤ H) {t y f : K} (h : SubmoduleLimitModel F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ bivariate_height_condition_2 G g 1 H A ∧ polynomial_height_growth_condition G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.weight_lt_of_boundary_bound g)
  have h_loc_21736 : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have h_le_1026 : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (h_loc_8034 i j).trans h_le_1026⟩⟩,
    ⟨h_le_2249.trans hg, fun j => (h_ne_zero_85 j).trans h_le_1026⟩, hAB⟩

private theorem representation_height_change_bound (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : bivariate_height_condition_2 G g k H A) (h_loc_5694 : polynomial_height_growth_condition G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    SubmoduleLimitModel F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, h_loc_5694.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (h_loc_5694.2 j).trans hc, hAB⟩

end Main

theorem function_field_valuation_criterion : valuation_elimination_condition_1 := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM h_monic_17 exists_weighted_homogeneous_monic_relation h_loc_19600 hd
  have hG : Num_100 G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have h_le_3798 : 0 ≤ height_1 P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _
  have h_ne_zero_173 : 0 ≤ H := h_le_3798.trans h_loc_19600
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ h_loc_19600
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, height_zero]; exact h_le_3798
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, height_zero]; exact h_le_3798
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => ht_nonneg_of_number_field _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _) (mem_support_iff.mpr hi))
  have form_nonneg_of_mem : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.le_iterate_of_growth k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact exists_weighted_homogeneous_monic_relation.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, h_loc_5694, hAB⟩ := exists_height_bounded_representation hG h_ne_zero_173 hb
    have trace_bound_of_entry_bounds := norm_eq_eval_eliminant hM h_monic_17 A
    have h_loc_3367 : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [aeval_mul_eq_gen_smul_1, map_smul, smul_eq_mul, IntermediateField.coe_mul, coe_aeval_adjoin_simple_gen]
    have hlo_169 : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr form_nonneg_of_mem.ne'
    have hB' : polynomial_height_growth_condition G g 2 H ((P.natDegree : F[X]) * B) :=
      polynomial_height_nat_mul hG h_ne_zero_173 (exists_weighted_homogeneous_monic_relation.1.trans (hg1 1)) h_loc_5694
    have core_of_structural_hypotheses : polynomial_height_growth_condition G g 8 H (elimination_polynomial P A) := eliminant_height_bound hG h_ne_zero_173 h_monic_17 form_nonneg_of_mem exists_weighted_homogeneous_monic_relation hPc hA
    have hA' : bivariate_height_condition_2 G g 10 H (C (P.natDegree : F[X]) * A - C (elimination_polynomial P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : polynomial_height_growth_condition G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          polynomial_height_condition_mono hG h_ne_zero_173 (polynomial_height_nat_mul hG h_ne_zero_173 (exists_weighted_homogeneous_monic_relation.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : polynomial_height_growth_condition G g 9 H (if i = 0 then elimination_polynomial P A else 0) := by
          split_ifs
          · exact polynomial_height_condition_mono hG h_ne_zero_173 core_of_structural_hypotheses (by norm_num)
          · exact zero_polynomial_height_bound (by positivity)
        exact polynomial_height_sub hG h_ne_zero_173 h1 h2
    refine representation_height_change_bound h_ne_zero_173 (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr form_nonneg_of_mem.ne') hB)
      hA' (polynomial_height_condition_mono hG h_ne_zero_173 hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at trace_bound_of_entry_bounds hAB ⊢
    rw [← trace_bound_of_entry_bounds, ← hAB, h_loc_3367, map_mul, map_natCast]
    field_simp
  · choose A B hB hA h_loc_5694 hAB using fun l => exists_height_bounded_representation (G := G) hG h_ne_zero_173 (hω l)
    obtain ⟨dif_105, h_loc_16134⟩ := basis_fraction_presentation 𝓑 hM h_monic_17 A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, polynomial_height_growth_condition G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => polynomial_height_prod hG h_ne_zero_173 _ _ (hcard _) fun k _ => h_loc_5694 k
    have h_loc_14659 : polynomial_height_growth_condition G g 4 H (∏ k, B k) := polynomial_height_prod hG h_ne_zero_173 _ _ (hcard _) fun k _ => h_loc_5694 k
    have hT : ∀ l b, polynomial_height_growth_condition G g 14 H (polynomial_evaluation_matrix P A B l b) := by
      intro l b
      have h1 : polynomial_height_growth_condition G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        polynomial_height_condition_mul hG h_ne_zero_173 (hPe l) (hPe b)
      have h2 : polynomial_height_growth_condition G g 12 H (elimination_polynomial P (A l * A b)) :=
        eliminant_height_bound hG h_ne_zero_173 h_monic_17 form_nonneg_of_mem exists_weighted_homogeneous_monic_relation hPc (product_height_bound hG h_ne_zero_173 (hA l) (hA b))
      simp only [polynomial_evaluation_matrix, Matrix.of_apply]
      exact polynomial_height_condition_mul hG h_ne_zero_173 (polynomial_height_condition_mono hG h_ne_zero_173 h1 (by norm_num)) h2
    have h_le_5292 : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : polynomial_height_growth_condition G g 19 H (polynomial_evaluation_matrix P A B).det := polynomial_height_det hG h_ne_zero_173 _ h_le_5292 hT
    have hadj : ∀ b a, polynomial_height_growth_condition G g 19 H ((polynomial_evaluation_matrix P A B).adjugate b a) :=
      polynomial_height_adjugate hG h_ne_zero_173 _ h_le_5292 hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((polynomial_evaluation_matrix P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with h_arg_7708
    have hA' : ∀ a, bivariate_height_condition_2 G g 27 H (A' a) := by
      intro a
      refine extension_bound_finset_sum hG h_ne_zero_173 _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : polynomial_height_growth_condition G g 21 H ((polynomial_evaluation_matrix P A B).adjugate b a * ∏ k, B k) :=
        polynomial_height_condition_mul hG h_ne_zero_173 (hadj b a) (polynomial_height_condition_mono hG h_ne_zero_173 h_loc_14659 (by norm_num))
      have h2 : polynomial_height_growth_condition G g 23 H ((polynomial_evaluation_matrix P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        polynomial_height_condition_mul hG h_ne_zero_173 h1 (polynomial_height_condition_mono hG h_ne_zero_173 (hPe b) (by norm_num))
      exact extension_bound_const_mul hG h_ne_zero_173 h2 (polynomial_height_level_mono hG h_ne_zero_173 (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (polynomial_evaluation_matrix P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := h_loc_16134
    refine ⟨fun a => representation_height_change_bound h_ne_zero_173 (hG' 27 (by norm_num)) dif_105 (hA' a)
      (polynomial_height_condition_mono hG h_ne_zero_173 hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := specialization_of_polynomial_relations 𝓑 hM h_monic_17 A B A' (fun _ => (polynomial_evaluation_matrix P A B).det) hAB hAB' l l' a
    have h_loc_20404 : polynomial_height_growth_condition G g 21 H (B l * B l') :=
      polynomial_height_condition_mul hG h_ne_zero_173 (polynomial_height_condition_mono hG h_ne_zero_173 (h_loc_5694 l) (k' := 19) (by norm_num))
        (polynomial_height_condition_mono hG h_ne_zero_173 (h_loc_5694 l') (k' := 19) (by norm_num))
    have hD : polynomial_height_growth_condition G g 38 H (B l * B l' * (polynomial_evaluation_matrix P A B).det) :=
      polynomial_height_condition_mono hG h_ne_zero_173 (polynomial_height_condition_mul hG h_ne_zero_173 h_loc_20404 (polynomial_height_condition_mono hG h_ne_zero_173 hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have h_loc_20711 : polynomial_height_growth_condition G g 38 H (elimination_polynomial P (A l * A l' * A' a)) :=
      eliminant_height_bound hG h_ne_zero_173 h_monic_17 form_nonneg_of_mem exists_weighted_homogeneous_monic_relation hPc (product_height_bound hG h_ne_zero_173
        (polynomial_height_level_mono hG h_ne_zero_173 (product_height_bound hG h_ne_zero_173 (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.transition_compatibility l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.lev_100 le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := polynomial_height_of_exact_division hG h_ne_zero_173 (mul_ne_zero (mul_ne_zero (hB l) (hB l')) dif_105) hD h_loc_20711.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end Corollaries_1.Curves_1
