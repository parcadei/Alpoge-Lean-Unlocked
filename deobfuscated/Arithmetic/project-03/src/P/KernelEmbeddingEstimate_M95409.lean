module
public import P.ExistsFiniteGeneratorsAffineImage_M23976

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.RelativeNumberFields
open Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
lemma sylvester_adjugate_expansion {R : Type*} [CommRing R] (f g : R[X]) {m n : ℕ}
    (h1 : (1 : R[X]) ∈ degreeLT R (m + n)) (hmn : 0 < m + n) :
    ((adjSylvester f g ⟨1, h1⟩).1 : R[X]) =
      ∑ i : Fin m, C ((sylvester f g m n).adjugate (Fin.castAdd n i) ⟨0, hmn⟩) * X ^ (i : ℕ) := by
  have wed_100 : (⟨1, h1⟩ : degreeLT R (m + n)) = degreeLT.basis R (m + n) ⟨0, hmn⟩ :=
    Subtype.ext (by simp)
  rw [wed_100, adjSylvester, Matrix.toLin_self]
  change ((∑ j, _ • degreeLT.basisProd R m n j).1 : R[X]) = _
  rw [Fin.sum_univ_add]
  simp [Prod.fst_sum, Polynomial.smul_eq_C_mul]

lemma degree_height_mul_bound {p q : F[X]} {a b : ℕ} {E₁ E₂ : ℝ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) (hp' : ∀ k, ht (p.coeff k) ≤ E₁) (hq' : ∀ k, ht (q.coeff k) ≤ E₂)
    (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    (p * q).natDegree ≤ a + b ∧ ∀ k, ht ((p * q).coeff k) ≤ (a + b + 1) * (1 + E₁ + E₂) := by
  have exists_weighted_homogeneous_monic_relation : (p * q).natDegree ≤ a + b := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  refine ⟨exists_weighted_homogeneous_monic_relation, fun k => ?_⟩
  have hpos : 0 ≤ ((a : ℝ) + b + 1) * (1 + E₁ + E₂) := by positivity
  have exc_101 : ht (0 : F) ≤ 0 := by simpa using ht_nat_cast_le_mul_log_two (F := F) 0
  by_cases hk : a + b < k
  · rw [coeff_eq_zero_of_natDegree_lt (exists_weighted_homogeneous_monic_relation.trans_lt hk)]
    linarith
  · replace hk := not_lt.mp hk
    rw [coeff_mul]
    refine (ht_sum_le_log_card_add_sum_ht _ _).trans ?_
    have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ht (p.coeff x.1 * q.coeff x.2) ≤
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (E₁ + E₂) :=
      Finset.sum_le_sum fun x _ => (height_mul_le _ _).trans (add_le_add (hp' _) (hq' _))
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul] at hsum
    rw [Finset.Nat.card_antidiagonal]
    have exh_100 : Real.log ((k + 1 : ℕ) : ℝ) ≤ k + 1 := by
      have := Real.log_le_self (x := ((k + 1 : ℕ) : ℝ)) (by positivity); push_cast at this ⊢
      linarith
    have hk' : (k : ℝ) ≤ a + b := by exact_mod_cast hk
    push_cast at hsum exh_100 ⊢
    nlinarith

lemma degree_height_prod_bound {ι : Type*} (s : Finset ι) (f : ι → F[X]) {d D : ℕ} {E : ℝ}
    (hd : ∀ i, (f i).natDegree ≤ d) (hE : ∀ i k, ht ((f i).coeff k) ≤ E) (h0 : 0 ≤ E)
    (hD : s.card * d ≤ D) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * d ∧
      ∀ k, ht ((∏ i ∈ s, f i).coeff k) ≤ (3 * ((D : ℝ) + 1)) ^ s.card * (1 + E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k => ?_⟩
    rw [Finset.prod_empty, coeff_one]
    have h1 : ht (1 : F) ≤ 0 := by simpa using ht_nat_cast_le_mul_log_two (F := F) 1
    have h_loc_23187 : ht (0 : F) ≤ 0 := by simpa using ht_nat_cast_le_mul_log_two (F := F) 0
    split_ifs <;> simp <;> linarith
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hD ⊢
    have hD' : s.card * d ≤ D := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hD
    obtain ⟨ih1, ih2⟩ := ih hD'
    rw [Finset.prod_insert ha]
    have hx : (1 : ℝ) ≤ (3 * ((D : ℝ) + 1)) ^ s.card :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    have hm := degree_height_mul_bound (hd a) ih1 (hE a) ih2 h0 (by positivity)
    refine ⟨hm.1.trans (by rw [Nat.succ_mul]; omega), fun k => (hm.2 k).trans ?_⟩
    have h_loc_1476 : ((d : ℝ) + ((s.card * d : ℕ) : ℝ) + 1) ≤ D + 1 := by
      have : d + s.card * d ≤ D := by rw [Nat.succ_mul] at hD; omega
      exact_mod_cast Nat.add_le_add_right this 1
    rw [pow_succ]
    set x := (3 * ((D : ℝ) + 1)) ^ s.card
    have number_field_polynomial_4 : 0 ≤ 1 + E := by linarith
    have h2 : 1 + E + x * (1 + E) ≤ 3 * x * (1 + E) := by nlinarith
    calc ((d : ℝ) + ((s.card * d : ℕ) : ℝ) + 1) * (1 + E + x * (1 + E))
        ≤ (D + 1) * (3 * x * (1 + E)) := by
          apply mul_le_mul h_loc_1476 h2 (by positivity) (by positivity)
      _ = x * (3 * ((D : ℝ) + 1)) * (1 + E) := by ring

lemma det_degree_and_height_bounds {N : ℕ} (M : Matrix (Fin N) (Fin N) F[X]) {d : ℕ} {E : ℝ}
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hE : ∀ i j k, ht ((M i j).coeff k) ≤ E) (h0 : 0 ≤ E) :
    M.det.natDegree ≤ N * d ∧ ∀ k, ht (M.det.coeff k) ≤
      2 * N.factorial * (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N * (1 + E) := by
  classical
  have h_loc_5629 : ∀ σ : Equiv.Perm (Fin N), (∏ i, M (σ i) i).natDegree ≤ N * d ∧
      ∀ k, ht ((∏ i, M (σ i) i).coeff k) ≤ (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N * (1 + E) :=
    fun σ => by
      simpa using degree_height_prod_bound Finset.univ (fun i => M (σ i) i) (D := N * d)
        (fun i => hd _ _) (fun i k => hE _ _ k) h0 (by simp)
  have h_loc_25190 : ∀ σ : Equiv.Perm (Fin N), ∀ p : F[X],
      Equiv.Perm.sign σ • p = p ∨ Equiv.Perm.sign σ • p = -p := by
    intro σ p; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, fun k => ?_⟩
  · rcases h_loc_25190 σ (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact (h_loc_5629 σ).1
    · rw [natDegree_neg]; exact (h_loc_5629 σ).1
  · rw [finsetSum_coeff]
    refine (ht_sum_le_log_card_add_sum_ht _ _).trans ?_
    set x := (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N
    have hx : (1 : ℝ) ≤ x :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (N * d) : (0 : ℝ) ≤ ((N * d : ℕ) : ℝ))])
    have h_le_1261 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
        ht ((Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff k) ≤ x * (1 + E) := by
      intro σ _
      rcases h_loc_25190 σ (∏ i, M (σ i) i) with h | h <;> rw [h]
      · exact (h_loc_5629 σ).2 k
      · rw [coeff_neg, height_neg_1]; exact (h_loc_5629 σ).2 k
    have hsum := Finset.sum_le_sum h_le_1261
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have exh_100 : Real.log (N.factorial : ℝ) ≤ N.factorial := Real.log_le_self (by positivity)
    have hf : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    have number_field_polynomial_4 : 0 ≤ 1 + E := by linarith
    nlinarith [mul_le_mul hf hx zero_le_one (by positivity : (0:ℝ) ≤ N.factorial)]

omit [NumberField F] [Field K] [Algebra F K] in
lemma factorial_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {N d : ℕ} (hN : N ≤ 2 * d) :
    3 * N * N.factorial * (3 * (N * d + 1)) ^ N ≤ G^[3] d ∧ N * d ≤ G^[3] d ∧ d ≤ G^[3] d := by
  have hb : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  have hsq : ∀ b, (b + 2) * (b + 2) ≤ G b := fun b => by
    rw [← pow_two]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  have h3 : G^[3] d = G (G (G d)) := rfl
  set u := G d with hu
  set w := G u with hw
  have hu1 := hsq d
  have hw1 := hsq u
  have hdu : d * d + 4 * d + 4 ≤ u := by nlinarith
  have huw : u * u ≤ w := by nlinarith
  have h_le_7863 : (d * d + 4 * d + 4) * (d * d + 4 * d + 4) ≤ u * u := Nat.mul_le_mul hdu hdu
  have h_loc_1758 : N * d ≤ 2 * d * d := by nlinarith
  have h_le_4175 : 3 * (N * d + 1) ≤ w := by nlinarith
  have h_le_5601 : 3 * N ≤ w := by nlinarith
  have h_le_5612 : 2 * N + 1 ≤ w + 2 := by nlinarith
  have hE : 3 * N * N.factorial * (3 * (N * d + 1)) ^ N ≤ w ^ (2 * N + 1) := by
    have h1 : N.factorial ≤ w ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by omega) N)
    have h2 : (3 * (N * d + 1)) ^ N ≤ w ^ N := Nat.pow_le_pow_left h_le_4175 N
    calc 3 * N * N.factorial * (3 * (N * d + 1)) ^ N ≤ w * w ^ N * w ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul h_le_5601 h1) h2
      _ = w ^ (2 * N + 1) := by ring
  have hwG : w ^ (2 * N + 1) ≤ G w :=
    ((Nat.pow_le_pow_left (Nat.le_add_right w 2) _).trans
      (Nat.pow_le_pow_right (by omega) h_le_5612)).trans (hG.2 w)
  rw [h3]
  refine ⟨hE.trans hwG, ?_, ?_⟩
  · exact (by nlinarith : N * d ≤ w).trans (hb w)
  · exact ((by nlinarith : d ≤ w)).trans (hb w)

lemma kernel_embedding_estimate {G : ℕ → ℕ} (hG : Num_100 G) {P A : F[X][X]} {t y : K} {d : ℕ} {h : ℝ}
    (hM : IntegralProjectiveFamily P t y) (hP : UniformBasisBound P d h) (hA : UniformBasisBound A d h) (h0 : 0 ≤ h) (h_ne_zero_861 : chart_pair_evaluation t y A ≠ 0) :
    ∃ (V : F[X][X]) (R : F[X]), R ≠ 0 ∧ UniformBasisBound V (G^[3] d) (G^[3] d * (1 + h)) ∧
      UniformBasisBound (C R) (G^[3] d) (G^[3] d * (1 + h)) ∧
      chart_pair_evaluation t y V * chart_pair_evaluation t y A = aeval t R := by
  classical
  have hlo_118 := resultant_ne_zero_of_chart_ne_zero hM h_ne_zero_861
  obtain ⟨⟨h_loc_13041, hPc⟩, h_loc_15897⟩ := hP
  obtain ⟨⟨valuation_test_element, h_loc_13737⟩, h_loc_8034⟩ := hA
  have h_lt_203 : 0 < P.natDegree := hM.natDegree_pos
  have hmn : 0 < P.natDegree + A.natDegree := by omega
  have h1 : (1 : F[X][X]) ∈ degreeLT F[X] (P.natDegree + A.natDegree) := by
    rw [mem_degreeLT, degree_one]; exact_mod_cast hmn
  have local_valuation_transfer_of_variable_family : P * ((adjSylvester P A ⟨1, h1⟩).2 : F[X][X]) +
      A * ((adjSylvester P A ⟨1, h1⟩).1 : F[X][X]) = C (P.resultant A) := by
    have := congr(($(sylveserMap_comp_adjSylvester P A (le_refl P.natDegree)
      (le_refl A.natDegree)) ⟨1, h1⟩).1)
    simpa [Algebra.smul_def] using this
  have hV := sylvester_adjugate_expansion P A h1 hmn
  set V : F[X][X] := ((adjSylvester P A ⟨1, h1⟩).1 : F[X][X]) with h_arg_13208
  have exi_115 : chart_pair_evaluation t y V * chart_pair_evaluation t y A = aeval t (P.resultant A) := by
    have := congrArg (fun Q => Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) local_valuation_transfer_of_variable_family
    simp only [eval₂_add, eval₂_mul, eval₂_C] at this
    have scaled_root_bound : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
    rw [scaled_root_bound, zero_mul, zero_add] at this
    simp only [chart_pair_evaluation]; rw [mul_comm]; simpa using this
  set N := P.natDegree + A.natDegree with h_loc_22791
  have hN : N ≤ 2 * d := by omega
  obtain ⟨h_loc_3752, h_arg_4355, hdb⟩ := factorial_le_iterate hG hN
  set S := sylvester P A P.natDegree A.natDegree with hS
  have exc_101 : ht (0 : F) ≤ 0 := by simpa using ht_nat_cast_le_mul_log_two (F := F) 0
  have mem_base_of_mem_dvr_localizations : ht (1 : F) ≤ 0 := by simpa using ht_nat_cast_le_mul_log_two (F := F) 1
  have h_loc_18716 : ∀ p : F[X], (p = 0 ∨ p = 1) → p.natDegree ≤ d ∧ ∀ k, ht (p.coeff k) ≤ h := by
    rintro p (rfl | rfl)
    · exact ⟨by simp, fun k => by simp only [coeff_zero]; linarith⟩
    · refine ⟨by simp, fun k => ?_⟩
      rw [coeff_one]; split_ifs <;> linarith
  have h_le_5668 : ∀ i j, (S i j).natDegree ≤ d ∧ ∀ k, ht ((S i j).coeff k) ≤ h := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact ⟨h_loc_13737 _, fun k => h_loc_8034 _ _⟩
      · exact h_loc_18716 0 (Or.inl rfl)
    | right j₁ =>
      simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact ⟨hPc _, fun k => h_loc_15897 _ _⟩
      · exact h_loc_18716 0 (Or.inl rfl)
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ N * d ∧ ∀ k, ht ((S.adjugate i j).coeff k) ≤
      2 * N.factorial * (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N * (1 + h) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have h_loc_576 : ∀ a b, ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ d ∧
        ∀ k, ht (((S.updateRow j (Pi.single i 1)) a b).coeff k) ≤ h := by
      intro a b
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h_loc_18716 1 (Or.inr rfl)
        · exact h_loc_18716 0 (Or.inl rfl)
      · exact h_le_5668 a b
    exact det_degree_and_height_bounds _ (fun a b => (h_loc_576 a b).1) (fun a b k => (h_loc_576 a b).2 k) h0
  have dif_105 := det_degree_and_height_bounds S (fun a b => (h_le_5668 a b).1) (fun a b k => (h_le_5668 a b).2 k) h0
  have hRS : P.resultant A = S.det := rfl
  set x : ℝ := (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N with hx
  have hQ : (3 * N * N.factorial : ℝ) * x ≤ G^[3] d := by
    rw [hx]; exact_mod_cast h_loc_3752
  have hx1 : (1 : ℝ) ≤ x :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (N * d) : (0 : ℝ) ≤ ((N * d : ℕ) : ℝ))])
  have hf : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hmn
  have h_le_3732 : (0 : ℝ) ≤ 1 + h := by linarith
  have hfx : (1 : ℝ) ≤ N.factorial * x := by nlinarith
  have h_loc_3471 : 2 * N.factorial * x * (1 + h) ≤ G^[3] d * (1 + h) := by
    apply mul_le_mul_of_nonneg_right _ h_le_3732
    nlinarith
  have hVc : ∀ k, V.coeff k = ∑ i : Fin P.natDegree,
      if k = (i : ℕ) then S.adjugate (Fin.castAdd A.natDegree i) ⟨0, hmn⟩ else 0 := by
    intro k; rw [hV, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  refine ⟨V, P.resultant A, hlo_118, ⟨⟨?_, fun k => ?_⟩, fun k l => ?_⟩,
    ⟨⟨?_, fun k => ?_⟩, fun k l => ?_⟩, exi_115⟩
  · rw [hV]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (i.is_lt.le.trans (h_loc_13041.trans hdb))
  · rw [hVc]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    split_ifs
    · exact (hadj _ _).1.trans h_arg_4355
    · simp
  · rw [hVc, finsetSum_coeff]
    refine (ht_sum_le_log_card_add_sum_ht _ _).trans ?_
    have h_loc_5629 : ∀ i ∈ (Finset.univ : Finset (Fin P.natDegree)),
        ht ((if k = (i : ℕ) then S.adjugate (Fin.castAdd A.natDegree i) ⟨0, hmn⟩ else 0).coeff l)
          ≤ 2 * N.factorial * x * (1 + h) := by
      intro i _
      split_ifs
      · exact (hadj _ _).2 l
      · simp only [coeff_zero]; nlinarith
    have hsum := Finset.sum_le_sum h_loc_5629
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [Finset.card_univ, Fintype.card_fin]
    have hm : (P.natDegree : ℝ) ≤ N := by exact_mod_cast Nat.le_add_right _ _
    have exh_100 : Real.log (P.natDegree : ℝ) ≤ P.natDegree := Real.log_le_self (by positivity)
    have h_le_4222 : (N : ℝ) + N * (2 * N.factorial * x * (1 + h)) ≤ G^[3] d * (1 + h) := by
      have e1 : 1 ≤ (N.factorial : ℝ) * x * (1 + h) := by nlinarith
      have e2 : (N : ℝ) ≤ N * (N.factorial * x * (1 + h)) :=
        le_mul_of_one_le_right (by positivity) e1
      have : (N : ℝ) + N * (2 * N.factorial * x * (1 + h)) ≤
          (3 * N * N.factorial : ℝ) * x * (1 + h) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right hQ h_le_3732)
    have h2 : (P.natDegree : ℝ) * (2 * N.factorial * x * (1 + h)) ≤
        N * (2 * N.factorial * x * (1 + h)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    linarith
  · simp
  · rw [coeff_C]; split_ifs
    · exact dif_105.1.trans h_arg_4355
    · simp
  · rw [coeff_C]; split_ifs
    · exact (dif_105.2 l).trans h_loc_3471
    · simp only [coeff_zero]; nlinarith

end Corollaries_1.Curves_1.RelativeNumberFields
