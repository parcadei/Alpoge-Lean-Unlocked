module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import P.LogHeightBaseChange_M80894

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.compatibility_condition_2
open NumberField Height Module

private lemma log_height_eq_zero_of_cube_eq_self {K ι : Type} [Field K] [AdmissibleAbsValues K] [Finite ι]
    (x : ι → K) (hx : x ^ 3 = x) : logHeight x = 0 := by
  have h := mulHeight_pow x 3
  rw [hx] at h
  have h1 := one_le_mulHeight x
  have : mulHeight x = 1 := by nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]
  simp [logHeight_eq_log_mulHeight, this]

private lemma log_height_minor_pair_le {K : Type} [Field K] [AdmissibleAbsValues K] {s : ℕ} {β : Type} [Fintype β]
    (r : Fin s → β → K) (hr : ∀ i, r i ≠ 0) (c₀ c₁ : Fin s → β) :
    logHeight ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] ≤
      totalWeight K * Real.log (s.factorial * 2) + ∑ i, logHeight (r i) := by
  classical
  let cs : Fin 2 → Fin s → β := ![c₀, c₁]
  let T : (Fin s → β) → K := fun I => ∏ i, r i (I i)
  let x : Equiv.Perm (Fin s) × Fin 2 → K := fun p => T (cs p.2 ∘ p.1)
  let A : Fin 2 × (Equiv.Perm (Fin s) × Fin 2) → K :=
    fun q => if q.1 = q.2.2 then ((Equiv.Perm.sign q.2.1 : ℤ) : K) else 0
  have dif_105 : ∀ j, (Matrix.of fun i k => r i (cs j k)).det = ∑ p, A (j, p) * x p := by
    intro j
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [A, x, T, ite_mul]
  have weierstrass_root_parameters : ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] =
      fun j => ∑ p, A (j, p) * x p := by
    funext j
    fin_cases j
    · simpa [cs] using dif_105 0
    · simpa [cs] using dif_105 1
  have hA : logHeight A = 0 := by
    refine log_height_eq_zero_of_cube_eq_self A (funext fun q => ?_)
    simp only [Pi.pow_apply, A]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign q.2.1) with h | h <;> simp [h] <;> norm_num
    · simp
  have hx : logHeight x ≤ ∑ i, logHeight (r i) := by
    have h1 : logHeight x ≤ logHeight T := logHeight_comp_le (fun p : Equiv.Perm (Fin s) × Fin 2 => cs p.2 ∘ p.1) T
    have h2 : logHeight T = ∑ i, logHeight (r i) := logHeight_fun_prod_eq (ι := fun _ => β) hr
    linarith
  have hcard : Nat.card (Equiv.Perm (Fin s) × Fin 2) = s.factorial * 2 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [weierstrass_root_parameters]
  have := logHeight_linearMap_apply_le A x
  rw [hcard, hA] at this
  push_cast at this
  linarith

private lemma log_twice_factorial_le_sq {s : ℕ} (hs : 1 ≤ s) : Real.log (s.factorial * 2) ≤ s ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s.factorial : ℝ) * 2 ≤ 2 * (s : ℝ) ^ s := by
    have := Nat.factorial_le_pow s
    have : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast this
    linarith
  have h_loc_5194 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have h_loc_23497 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  calc Real.log (s.factorial * 2) ≤ Real.log (2 * (s : ℝ) ^ s) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log 2 + s * Real.log s := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 1 + s * (s - 1) := by gcongr
    _ ≤ s ^ 2 := by nlinarith

private lemma log_height_algebra_map_eq_finrank_mul_4 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (y : F) : logHeight₁ (algebraMap F L y) = finrank F L * logHeight₁ y := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← log_height_base_change_1]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma exists_injective_minor_det_ne_zero {L β : Type} [Field L] [Fintype β] {s : ℕ} (r : Fin s → β → L)
    (hr : LinearIndependent L r) :
    ∃ c : Fin s → β, Function.Injective c ∧ (Matrix.of fun i k => r i (c k)).det ≠ 0 := by
  classical
  let A : Matrix (Fin s) β L := Matrix.of r
  have hrank : A.rank = s := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hr).trans (Fintype.card_fin s)
  have htop : Submodule.span L (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' L A.col
  rw [htop] at commuting_matrix_polynomial_relation
  let bs : Basis κ L (Fin s → L) := Basis.mk hli (by rw [commuting_matrix_polynomial_relation])
  let e : κ ≃ Fin s := bs.indexEquiv (Pi.basisFun L (Fin s))
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_⟩
  have hcol : LinearIndependent L (Matrix.of fun i k => r i ((a ∘ e.symm) k)).col := by
    have hc : (Matrix.of fun i k => r i ((a ∘ e.symm) k)).col = (A.col ∘ a) ∘ e.symm := by
      ext k i
      rfl
    rw [hc]
    exact hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero

theorem galois_family_height_bound {F L α β : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [Fintype α] [Fintype β] (v : α → β → L)
    (wed_100 : ∀ (s : L ≃ₐ[F] L) a, ∃ a', ∀ b, s (v a b) = v a' b) (h : ℝ) (hh : ∀ a, logHeight (v a) ≤ h) :
    ∃ (s : ℕ) (w : Fin s → β → F), s ≤ Fintype.card β ∧
      Submodule.span L (Set.range fun i b => algebraMap F L (w i b)) = Submodule.span L (Set.range v) ∧
      ∀ i b, finrank F L * logHeight₁ (w i b) ≤ s * h + s ^ 2 * finrank ℚ L := by
  classical
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' L v
  haveI : Finite κ := Finite.of_injective a ha
  set s := Nat.card κ
  let e : κ ≃ Fin s := Finite.equivFin κ
  let r : Fin s → β → L := fun i => v (a (e.symm i))
  have h_linIndep_61 : LinearIndependent L r := hli.comp e.symm e.symm.injective
  have h_loc_19 : Submodule.span L (Set.range r) = Submodule.span L (Set.range v) := by
    rw [← hlo_136]
    congr 1
    ext y
    simp only [Set.mem_range, Function.comp_apply, r]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨k, hk⟩ => ⟨e k, by simpa using hk⟩⟩
  have hr0 : ∀ i, r i ≠ 0 := fun i => h_linIndep_61.ne_zero i
  obtain ⟨c, hc, hN⟩ := exists_injective_minor_det_ne_zero r h_linIndep_61
  let Mat : Matrix (Fin s) β L := Matrix.of r
  let N : Matrix (Fin s) (Fin s) L := Matrix.of fun i k => r i (c k)
  let W : Matrix (Fin s) β L := Matrix.of fun j b => N.cramer (fun i => r i b) j / N.det
  have h_le_634 : IsUnit N.det := isUnit_iff_ne_zero.2 hN
  have h_loc_12515 : N * W = Mat := by
    ext i b
    have hc := congrFun (Matrix.mulVec_cramer N (fun i => r i b)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hc
    simp only [Matrix.mul_apply, W, Mat, Matrix.of_apply, mul_div_assoc', ← Finset.sum_div, hc]
    exact mul_div_cancel_left₀ _ hN
  have h_loc_20907 : W = N⁻¹ * Mat := by
    rw [← h_loc_12515]
    exact (Matrix.nonsing_inv_mul_cancel_left N W h_le_634).symm
  have hfix : ∀ τ : L ≃ₐ[F] L, ∀ j b, τ (W j b) = W j b := by
    intro τ
    have hQ : ∀ i, ∃ q : Fin s → L, ∑ k, q k • r k = fun b => τ (r i b) := by
      intro i
      obtain ⟨a', ha'⟩ := wed_100 τ (a (e.symm i))
      have hmem : (fun b => τ (r i b)) ∈ Submodule.span L (Set.range r) := by
        rw [h_loc_19]
        exact Submodule.subset_span ⟨a', funext fun b => (ha' b).symm⟩
      exact (Submodule.mem_span_range_iff_exists_fun L).1 hmem
    choose Q hQ using hQ
    have h_le_3085 : ∀ i b, τ (r i b) = ∑ k, Q i k * r k b := fun i b => by
      rw [← congrFun (hQ i) b]
      simp [Finset.sum_apply]
    let h_loc_11109 : Matrix (Fin s) (Fin s) L := Matrix.of Q
    have h_le_6668 : N.map τ = h_loc_11109 * N := by
      ext i k
      simp [N, h_loc_11109, Matrix.mul_apply, h_le_3085]
    have h_loc_15279 : Mat.map τ = h_loc_11109 * Mat := by
      ext i b
      simp [Mat, h_loc_11109, Matrix.mul_apply, h_le_3085]
    have h_loc_16129 : N.map τ * W.map τ = Mat.map τ := by
      ext i b
      rw [← h_loc_12515]
      simp [Matrix.mul_apply, map_sum, map_mul]
    have dif_105 : IsUnit (N.map τ).det := by
      have : (N.map τ).det = τ N.det := by
        simpa using (RingHom.map_det (τ : L →+* L) N).symm
      rw [this]
      exact isUnit_iff_ne_zero.2 ((map_ne_zero τ).2 hN)
    have hW : W.map τ = W := by
      have h2 : N.map τ * W.map τ = N.map τ * W := by
        rw [h_loc_16129, h_loc_15279, h_le_6668, Matrix.mul_assoc, h_loc_12515]
      rw [← Matrix.nonsing_inv_mul_cancel_left (N.map τ) (W.map τ) dif_105, h2,
        Matrix.nonsing_inv_mul_cancel_left (N.map τ) W dif_105]
    intro j b
    simpa using congrFun (congrFun hW j) b
  have h_loc_322 : ∀ j b, W j b ∈ Set.range (algebraMap F L) := fun j b =>
    (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun τ => hfix τ j b
  choose w hw using h_loc_322
  refine ⟨s, w, ?_, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective c hc
  ·
    have h_loc_24996 : (fun i b => algebraMap F L (w i b)) = fun j b => W j b := by
      funext i b
      exact hw i b
    rw [h_loc_24996, ← h_loc_19]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show (fun b => W j b) ∈ (Submodule.span L (Set.range r) : Set (β → L))
      have : (fun b => W j b) = ∑ k, N⁻¹ j k • r k := by
        funext b
        rw [h_loc_20907]
        simp [Matrix.mul_apply, Finset.sum_apply, Mat]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show r i ∈ (Submodule.span L (Set.range fun j b => W j b) : Set (β → L))
      have : r i = ∑ k, N i k • fun b => W k b := by
        funext b
        have := congrFun (congrFun h_loc_12515 i) b
        simp only [Matrix.mul_apply, Mat, Matrix.of_apply] at this
        simp [Finset.sum_apply, this]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro j b
    have hs : 1 ≤ s := Fin.pos j
    have h_loc_2384 : W j b = (Matrix.of fun i k => r i (Function.update c j b k)).det /
        (Matrix.of fun i k => r i (c k)).det := by
      simp only [W, Matrix.of_apply, Matrix.cramer_apply]
      congr 2
      ext i k
      simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply, N]
      split_ifs <;> rfl
    rw [← log_height_algebra_map_eq_finrank_mul_4 (L := L), hw j b, h_loc_2384, logHeight₁_div_eq_logHeight]
    refine (log_height_minor_pair_le r hr0 _ c).trans ?_
    have hsum : ∑ i, logHeight (r i) ≤ s * h := by
      calc ∑ i, logHeight (r i) ≤ ∑ _i : Fin s, h := Finset.sum_le_sum fun i _ => hh _
        _ = s * h := by simp
    have exh_100 := log_twice_factorial_le_sq hs
    rw [totalWeight_eq_finrank]
    have : (finrank ℚ L : ℝ) * Real.log (s.factorial * 2) ≤ finrank ℚ L * s ^ 2 :=
      mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)
    linarith

end Corollaries_1.LogCotangent_1.compatibility_condition_2
