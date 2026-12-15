module
public import P.UniformBasisBound_M21076

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.RelativeNumberFields
open Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def local_bivariate_eval {t y : K} {O : poi_100 F K} (h_mem_1748 : t ∈ O.1) (h_mem_1530 : y ∈ O.1) :
    F[X][X] →+* O.1 :=
  eval₂RingHom (eval₂RingHom ((algebraMap F K).codRestrict O.1 fun c => O.2.1 c) ⟨t, h_mem_1748⟩) ⟨y, h_mem_1530⟩

omit [NumberField F] in
lemma coe_chart_pair_evaluation {t y : K} {O : poi_100 F K} (h_mem_1748 : t ∈ O.1) (h_mem_1530 : y ∈ O.1)
    (A : F[X][X]) : ((local_bivariate_eval h_mem_1748 h_mem_1530 A : O.1) : K) = chart_pair_evaluation t y A := by
  have key : (SubringClass.subtype O.1).comp (local_bivariate_eval h_mem_1748 h_mem_1530) =
      eval₂RingHom (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    ext <;> simp [local_bivariate_eval]
  exact congr($key A)

lemma residue_chart_pair_evaluation (hV : ded_100) {t y : K} {O : poi_100 F K} (h_mem_1748 : t ∈ O.1)
    (h_mem_1530 : y ∈ O.1) (A : F[X][X]) :
    chart_pair_evaluation t y A ∈ O.1 ∧ value_1 O (chart_pair_evaluation t y A) = A.evalEval (value_1 O t) (value_1 O y) := by
  have hmem : chart_pair_evaluation t y A ∈ O.1 := by
    rw [← coe_chart_pair_evaluation h_mem_1748 h_mem_1530 A]; exact (local_bivariate_eval h_mem_1748 h_mem_1530 A).2
  refine ⟨hmem, ?_⟩
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have key : φ.comp (local_bivariate_eval h_mem_1748 h_mem_1530) = evalEvalRingHom (value_1 O t) (value_1 O y) := by
    ext c <;> simp [local_bivariate_eval, hφ, hc]
  have := congr($key A)
  simp only [RingHom.comp_apply, hφ, coe_chart_pair_evaluation] at this
  exact this

lemma value_inv (hV : ded_100) {O : poi_100 F K} {f : K} (hf : f ∈ O.1)
    (h : value_1 O f ≠ 0) : f⁻¹ ∈ O.1 ∧ value_1 O f⁻¹ = (value_1 O f)⁻¹ := by
  obtain ⟨φ, hφ, -, hinv⟩ := (hV F K).1 O
  have hi : f⁻¹ ∈ O.1 := hinv f h
  refine ⟨hi, ?_⟩
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    apply h
    have := hφ ⟨0, O.1.zero_mem⟩
    rw [← this]
    exact map_zero φ
  have hmul : φ ⟨f, hf⟩ * φ ⟨f⁻¹, hi⟩ = 1 := by
    rw [← map_mul, ← map_one φ]
    congr 1
    ext
    simp [eq_zero_of_rat_mul_integral]
  rw [hφ, hφ] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

lemma inv_mem_and_value_zero_of_not_mem (hV : ded_100) {O : poi_100 F K} {f : K} (hf : f ∉ O.1) :
    f⁻¹ ∈ O.1 ∧ value_1 O f⁻¹ = 0 := by
  have hi : f⁻¹ ∈ O.1 := (O.1.mem_or_inv_mem f).resolve_left hf
  refine ⟨hi, ?_⟩
  by_contra h
  obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
  exact hf (by simpa using hinv f⁻¹ h)

lemma aeval_mem_and_value_eq_eval (hV : ded_100) {t : K} {O : poi_100 F K} (h_mem_1748 : t ∈ O.1)
    (q : F[X]) : aeval t q ∈ O.1 ∧ value_1 O (aeval t q) = q.eval (value_1 O t) := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hmem : ∀ q : F[X], aeval t q ∈ O.1 := fun q => by
    induction q using Polynomial.induction_on with
    | C c => simpa using O.2.1 c
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n c _ =>
      simpa using mul_mem (O.2.1 c) (pow_mem h_mem_1748 (n + 1))
  refine ⟨hmem q, ?_⟩
  have key : ∀ q : F[X], φ ⟨aeval t q, hmem q⟩ = q.eval (value_1 O t) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => simpa [hφ] using hc c
    | add p q hp hq =>
      have : (⟨aeval t (p + q), hmem (p + q)⟩ : O.1) =
          ⟨aeval t p, hmem p⟩ + ⟨aeval t q, hmem q⟩ := by
        ext; simp
      rw [this, map_add, hp, hq, eval_add]
    | monomial n c _ =>
      have : (⟨aeval t (C c * X ^ (n + 1)), hmem _⟩ : O.1) =
          ⟨algebraMap F K c, O.2.1 c⟩ * (⟨t, h_mem_1748⟩ ^ (n + 1)) := by
        ext; simp
      rw [this, map_mul, map_pow, hφ, hφ, hc]
      simp
  rw [← key q, hφ]

lemma card_vanishing_places_le (hV : ded_100) {t : K} (trace_bound_of_entry_bounds : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {q : F[X]} (hq : q ≠ 0) :
    {O : poi_100 F K | q.eval (value_1 O t) = 0}.encard ≤ (q.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) := by
  classical
  have hsub : {O : poi_100 F K | q.eval (value_1 O t) = 0} ⊆
      ⋃ c ∈ q.roots.toFinset, {O : poi_100 F K | value_1 O t = c} := by
    intro O hO
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
    exact ⟨value_1 O t, (mem_roots hq).2 hO, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c _ => (hV F K).2 t trace_bound_of_entry_bounds hfin c).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (q.roots.toFinset.card : ℕ) ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' q)
  push_cast
  gcongr

lemma poles_card_le_twice_finrank (hV : ded_100) {t : K} (trace_bound_of_entry_bounds : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) : {O : poi_100 F K | t ∉ O.1}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := by
  have e : F⟮t⁻¹⟯ = F⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self F t)
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self F t⁻¹)
  have h_loc_1143 : Transcendental F t⁻¹ := fun h => trace_bound_of_entry_bounds (IsAlgebraic.inv_iff.mp h)
  have h_loc_13710 : FiniteDimensional F⟮t⁻¹⟯ K := by rw [e]; exact hfin
  have hc := (hV F K).2 t⁻¹ h_loc_1143 h_loc_13710 0
  rw [e] at hc
  refine (Set.encard_le_encard fun O hO => ?_).trans hc
  exact (inv_mem_and_value_zero_of_not_mem hV hO).2

omit [NumberField F] in
lemma IntegralProjectiveFamily.exists_finite_generators_affine_image {P : F[X][X]} {t y : K} (hM : IntegralProjectiveFamily P t y) :
    FiniteDimensional F⟮t⟯ K ∧ finrank F⟮t⟯ K = P.natDegree :=
  ⟨Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos), hM.natDegree_eq.symm⟩

lemma root_mem_of_leading_coeff (hV : ded_100) {P : F[X][X]} {t y : K} (hM : IntegralProjectiveFamily P t y)
    {O : poi_100 F K} (h_mem_1748 : t ∈ O.1) (hlc : P.leadingCoeff.eval (value_1 O t) ≠ 0) : y ∈ O.1 := by
  by_contra hy
  obtain ⟨hz, h_loc_8439⟩ := inv_mem_and_value_zero_of_not_mem hV hy
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hy0 : y ≠ 0 := fun h => hy (h ▸ O.1.zero_mem)
  set n := P.natDegree
  have scaled_root_bound := hM.root
  rw [eval₂_eq_sum_range] at scaled_root_bound
  have hsum : ∑ i ∈ Finset.range (n + 1), aeval t (P.coeff i) * y⁻¹ ^ (n - i) = 0 := by
    have : ∑ i ∈ Finset.range (n + 1), aeval t (P.coeff i) * y⁻¹ ^ (n - i) =
        (∑ i ∈ Finset.range (n + 1), aeval t (P.coeff i) * y ^ i) * y⁻¹ ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have combine_arithmetic_bounds : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      congr 1
      rw [show n = (n - i) + i by omega, pow_add, inv_pow, inv_pow, inv_pow]
      field_simp
      rw [show n - i + i - i = n - i by omega]
    rw [this]
    simpa using Or.inl scaled_root_bound
  have hmem : ∀ i, aeval t (P.coeff i) ∈ O.1 := fun i => (aeval_mem_and_value_eq_eval hV h_mem_1748 _).1
  let s : O.1 := ∑ i ∈ Finset.range (n + 1), ⟨aeval t (P.coeff i), hmem i⟩ * ⟨y⁻¹, hz⟩ ^ (n - i)
  have hs0 : s = 0 := by
    ext
    simpa [s] using hsum
  have h_loc_8973 : φ ⟨y⁻¹, hz⟩ = 0 := by rw [hφ]; exact h_loc_8439
  have h_surj_15 : φ s = P.leadingCoeff.eval (value_1 O t) := by
    simp only [s]
    rw [map_sum, Finset.sum_eq_single n]
    · rw [map_mul, map_pow, hφ, Nat.sub_self, pow_zero, mul_one]
      exact (aeval_mem_and_value_eq_eval hV h_mem_1748 _).2
    · intro i hi combine_arithmetic_bounds
      have : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) combine_arithmetic_bounds
      rw [map_mul, map_pow, h_loc_8973, zero_pow (by omega : n - i ≠ 0), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  rw [hs0, map_zero] at h_surj_15
  exact hlc h_surj_15.symm

omit [NumberField F] in
lemma nat_degree_det_le_1 {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {d : ℕ}
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

omit [NumberField F] in
lemma sylvester_entry_degree {P A : F[X][X]} {d : ℕ} (hP : DegreeLe_1 P d)
    (hA : DegreeLe_1 A d) (m n : ℕ) (i j : Fin (m + n)) :
    (P.sylvester A m n i j).natDegree ≤ d := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hA.2 _
    · simp
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hP.2 _
    · simp

omit [NumberField F] in
lemma resultant_ne_zero_of_chart_ne_zero {P A : F[X][X]} {t y : K} (hM : IntegralProjectiveFamily P t y)
    (h_ne_zero_861 : chart_pair_evaluation t y A ≠ 0) : P.resultant A ≠ 0 := by
  classical
  let s : F⟮t⟯ := IntermediateField.AdjoinSimple.gen F t
  let ψ : F[X] →+* F⟮t⟯ := (aeval s).toRingHom
  have h1 : ∀ r : F[X], algebraMap F⟮t⟯ K (ψ r) = aeval t r := fun r => by
    simp [ψ, s]
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom :=
    RingHom.ext fun r => h1 r
  have hψ : Function.Injective ψ := by
    intro p q hpq
    have : aeval t p = aeval t q := by rw [← h1, ← h1, hpq]
    exact (transcendental_iff_injective.mp hM.transcendental) this
  have exi_115 : ∀ B : F[X][X], aeval y (B.map ψ) = chart_pair_evaluation t y B := fun B => by
    rw [aeval_def, eval₂_map, hcomp]
    rfl
  have hpos : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have h_le_2818 : (minpoly F⟮t⟯ y).natDegree = (P.map ψ).natDegree := by
    rw [natDegree_map_eq_of_injective hψ, hM.natDegree_eq, ← IntermediateField.adjoin.finrank hint,
      htop, IntermediateField.finrank_top']
  have scaled_root_bound : aeval y (P.map ψ) = 0 := by rw [exi_115]; exact hM.root
  obtain ⟨u, hu⟩ := minpoly.dvd F⟮t⟯ y scaled_root_bound
  have hP0 : P.map ψ ≠ 0 := by
    intro h0
    have := hM.natDegree_pos
    rw [← natDegree_map_eq_of_injective hψ, h0, natDegree_zero] at this
    exact lt_irrefl 0 this
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hP0 hu
  have hm0 : minpoly F⟮t⟯ y ≠ 0 := minpoly.ne_zero hint
  have h_loc_9406 : u.natDegree = 0 := by
    have := congrArg natDegree hu
    rw [natDegree_mul hm0 hu0, ← h_le_2818] at this
    omega
  have hcu : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero h_loc_9406
  have hc0 : u.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hcu; exact hu0 hcu
  have h_loc_5277 : IsCoprime (minpoly F⟮t⟯ y) (A.map ψ) := by
    rw [(minpoly.irreducible hint).coprime_iff_not_dvd]
    rintro ⟨w, hw⟩
    apply h_ne_zero_861
    rw [← exi_115, hw, map_mul, minpoly.aeval, zero_mul]
  have h_loc_7110 : IsCoprime u (A.map ψ) := by
    rw [hcu]
    exact isCoprime_one_left.of_isCoprime_of_dvd_left (isUnit_C.mpr hc0.isUnit).dvd
  have hcop : IsCoprime (P.map ψ) (A.map ψ) := by
    rw [hu]; exact h_loc_5277.mul_left h_loc_7110
  have hres := resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ, resultant_map_map] at hres
  intro h0
  exact hres (by rw [h0, map_zero])

omit [NumberField F] in
lemma exists_bounded_eliminant_2 {P A : F[X][X]} {t y : K} {d : ℕ} (hM : IntegralProjectiveFamily P t y) (hP : DegreeLe_1 P d)
    (hA : DegreeLe_1 A d) (h_ne_zero_861 : chart_pair_evaluation t y A ≠ 0) :
    ∃ (V : F[X][X]) (R : F[X]), R ≠ 0 ∧ R.natDegree ≤ 2 * d * d ∧
      chart_pair_evaluation t y V * chart_pair_evaluation t y A = aeval t R := by
  classical
  have hm : P.natDegree ≠ 0 := hM.natDegree_pos.ne'
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant P A le_rfl le_rfl (Or.inl hm)
  refine ⟨q, P.resultant A, resultant_ne_zero_of_chart_ne_zero hM h_ne_zero_861, ?_, ?_⟩
  · refine (nat_degree_det_le_1 _ (sylvester_entry_degree hP hA _ _)).trans ?_
    have h1 := hP.1
    have h2 := hA.1
    nlinarith
  · have := congrArg (fun B : F[X][X] => chart_pair_evaluation t y B) e
    simp only [chart_pair_evaluation, eval₂_add, eval₂_mul, hM.root, zero_mul, zero_add, eval₂_C] at this
    rw [mul_comm]
    exact this

lemma chart_derivative_ne_zero_1 {P : F[X][X]} {t y : K} (hM : IntegralProjectiveFamily P t y) :
    chart_pair_evaluation t y (derivative P) ≠ 0 := by
  classical
  set L := F⟮t⟯ with hL
  let ψ : F[X] →ₐ[F] L := aeval (AdjoinSimple.gen F t)
  have hψ : (algebraMap L K).comp ψ.toRingHom = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    ext c
    · simp [ψ]
    · simp [ψ]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : aeval t c = 0 := by
      have := congrArg (fun r => r c) hψ
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [← this, hc, map_zero]
    exact (transcendental_iff_injective.mp hM.transcendental) (h1.trans (map_zero _).symm)
  set Q : L[X] := P.map ψ.toRingHom with hQ
  have h_le_3407 : Q.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  have hpos : 0 < Q.natDegree := h_le_3407 ▸ hM.natDegree_pos
  have exi_115 : ∀ p : F[X][X], aeval y (p.map ψ.toRingHom) = chart_pair_evaluation t y p := by
    intro p
    rw [aeval_def, eval₂_map, hψ]
    rfl
  have h_loc_1230 : derivative Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p => p.coeff (Q.natDegree - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have hn : Q.natDegree - 1 + 1 = Q.natDegree := Nat.sub_add_cancel hpos
    rw [hn] at hc
    have hlc : Q.coeff Q.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (by intro h; rw [h, natDegree_zero] at hpos; exact lt_irrefl _ hpos)
    rcases mul_eq_zero.mp hc with h | h
    · exact hlc h
    · have : ((Q.natDegree - 1 : ℕ) : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Q.natDegree - 1)
      exact this h
  intro house_zero_2
  have scaled_root_bound : aeval y (derivative Q) = 0 := by
    rw [hQ, derivative_map, exi_115]
    exact house_zero_2
  have htop : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [hL, IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hM.adjoin_eq
  have hfin : FiniteDimensional L K :=
    Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)
  have hint : IsIntegral L y := IsIntegral.of_finite L y
  have hrank : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, hM.natDegree_eq,
      (IntermediateField.equivOfEq htop).toLinearEquiv.finrank_eq, IntermediateField.finrank_top']
  have hle := minpoly.degree_le_of_ne_zero L y h_loc_1230 scaled_root_bound
  have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
  rw [degree_eq_natDegree (minpoly.ne_zero hint), degree_eq_natDegree h_loc_1230] at hle
  have h2 := WithBot.coe_le_coe.mp hle
  exact absurd (h2.trans_lt (hlt.trans_eq (h_le_3407.trans hrank.symm))) (lt_irrefl _)

end Corollaries_1.Curves_1.RelativeNumberFields
